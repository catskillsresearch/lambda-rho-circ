#!/usr/bin/env python3
"""Assemble arxiv.tex, dependency diagrams (SVG + PNG), and inlined Lean listings."""
from __future__ import annotations

import html
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "Writeup"))

from catalog import CHAPTERS, MODULES  # type: ignore

FIG = ROOT / "figures"
QUOTES = json.loads((ROOT / "Writeup" / "quotes.json").read_text(encoding="utf-8"))


def imports_of(path: Path) -> list[str]:
    src = path.read_text(encoding="utf-8")
    found = []
    for m in re.finditer(r"^(?:public\s+)?import\s+(\S+)", src, re.M):
        mod = m.group(1)
        if mod.startswith("LambdaRhoCirc"):
            found.append(mod)
    return found


def mod_to_file(mod: str) -> str:
    return "LambdaRhoCirc.lean" if mod == "LambdaRhoCirc" else mod.replace(".", "/") + ".lean"


def check_catalog() -> None:
    repo_files = {
        str(p.relative_to(ROOT))
        for p in ROOT.rglob("*.lean")
        if ".lake" not in p.parts
        and p.name not in {"LambdaRhoCirc.lean", "Challenge.lean", "Solution.lean"}
    }
    cat_files = {m["file"] for m in MODULES}
    missing = sorted(repo_files - cat_files)
    extra = sorted(cat_files - repo_files)
    if missing or extra:
        raise SystemExit(f"Catalog mismatch! missing={missing}, extra={extra}")


def wrap_lines(text: str, width: int = 24) -> list[str]:
    words = text.split()
    lines: list[str] = []
    cur = ""
    for w in words:
        trial = w if not cur else cur + " " + w
        if cur and len(trial) > width:
            lines.append(cur)
            cur = w
        else:
            cur = trial
    if cur:
        lines.append(cur)
    return lines


def compute_layers(node_ids: list[str], edges: list[tuple[str, str]]) -> dict[str, int]:
    """Cycle-safe longest-path layering with compacted layers (A -> B means A sits above B)."""
    # Filter out back-edges in cycles using DFS order so layering is always acyclic
    adj: dict[str, list[str]] = {n: [] for n in node_ids}
    for a, b in edges:
        if a in adj and b in adj and a != b:
            adj[a].append(b)
    color: dict[str, int] = {n: 0 for n in node_ids}
    dag_edges: list[tuple[str, str]] = []
    def dfs(u: str) -> None:
        color[u] = 1
        for v in adj[u]:
            if color[v] == 1:
                continue  # skip cycle back-edge
            dag_edges.append((u, v))
            if color[v] == 0:
                dfs(v)
        color[u] = 2
    for n in node_ids:
        if color[n] == 0:
            dfs(n)
    level: dict[str, int] = {n: 0 for n in node_ids}
    for _ in range(len(node_ids)):
        changed = False
        for a, b in dag_edges:
            if level[b] < level[a] + 1:
                level[b] = level[a] + 1
                changed = True
        if not changed:
            break
    # Compact used layers so there are never empty horizontal bands
    used = sorted(set(level.values()))
    remap = {v: i for i, v in enumerate(used)}
    return {n: remap[v] for n, v in level.items()}


def render_diagram(name: str, nodes: list[tuple[str, str]], edges: list[tuple[str, str]]) -> None:
    """Render a layered DAG to both SVG and 300-DPI PNG (via standalone TikZ + pdftoppm)."""
    FIG.mkdir(exist_ok=True)
    node_ids = [k for k, _ in nodes]
    label_map = {k: wrap_lines(lbl, 24) for k, lbl in nodes}
    layers = compute_layers(node_ids, edges)

    # Group by layer; if all in layer 0 (disconnected), arrange in 2-column grid
    max_layer = max(layers.values()) if layers else 0
    if max_layer == 0 and len(node_ids) > 2:
        for idx, nid in enumerate(node_ids):
            layers[nid] = idx // 2
        max_layer = max(layers.values())

    by_layer: dict[int, list[str]] = {}
    for nid in node_ids:
        by_layer.setdefault(layers[nid], []).append(nid)

    # Coordinate layout in cm (for TikZ) and px (for SVG)
    box_w_cm = 4.4
    h_gap_cm = 0.8
    v_step_cm = 2.4
    pos_cm: dict[str, tuple[float, float]] = {}
    for ly in range(max_layer + 1):
        row = by_layer.get(ly, [])
        total_w = len(row) * box_w_cm + max(0, len(row) - 1) * h_gap_cm
        start_x = -total_w / 2.0 + box_w_cm / 2.0
        for i, nid in enumerate(row):
            x = start_x + i * (box_w_cm + h_gap_cm)
            y = -ly * v_step_cm
            pos_cm[nid] = (x, y)

    # 1. Write clean SVG
    scale = 42.0  # px per cm
    xs = [p[0] for p in pos_cm.values()]
    ys = [p[1] for p in pos_cm.values()]
    min_x = (min(xs) - box_w_cm / 2 - 0.5) * scale
    max_x = (max(xs) + box_w_cm / 2 + 0.5) * scale
    min_y = (-max(ys) - 1.1) * scale
    max_y = (-min(ys) + 1.1) * scale
    svg_w = max_x - min_x
    svg_h = max_y - min_y
    box_w_px = box_w_cm * scale
    box_h_px = 1.25 * scale

    svg_lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{svg_w:.0f}" height="{svg_h:.0f}" '
        f'viewBox="{min_x:.1f} {min_y:.1f} {svg_w:.1f} {svg_h:.1f}">',
        "<defs><marker id='arr' viewBox='0 0 10 10' refX='9' refY='5' markerWidth='7' markerHeight='7' orient='auto-start-reverse'>"
        "<path d='M 0 1 L 10 5 L 0 9 z' fill='#1b5e20'/></marker></defs>",
        f"<rect x='{min_x:.1f}' y='{min_y:.1f}' width='{svg_w:.1f}' height='{svg_h:.1f}' fill='white'/>",
    ]
    for a, b in edges:
        if a not in pos_cm or b not in pos_cm:
            continue
        ax, ay = pos_cm[a][0] * scale, -pos_cm[a][1] * scale
        bx, by = pos_cm[b][0] * scale, -pos_cm[b][1] * scale
        y1 = ay + box_h_px / 2
        y2 = by - box_h_px / 2
        mid_y = (y1 + y2) / 2
        svg_lines.append(
            f"<path d='M {ax:.1f} {y1:.1f} C {ax:.1f} {mid_y:.1f}, {bx:.1f} {mid_y:.1f}, {bx:.1f} {y2:.1f}' "
            f"fill='none' stroke='#1b5e20' stroke-width='1.5' marker-end='url(#arr)'/>"
        )
    for nid, _ in nodes:
        cx, cy = pos_cm[nid][0] * scale, -pos_cm[nid][1] * scale
        rx, ry = cx - box_w_px / 2, cy - box_h_px / 2
        svg_lines.append(
            f"<rect x='{rx:.1f}' y='{ry:.1f}' width='{box_w_px:.1f}' height='{box_h_px:.1f}' "
            f"rx='5' fill='#f2f8f2' stroke='#1b5e20' stroke-width='1.4'/>"
        )
        lns = label_map[nid]
        line_h = 15
        start_ty = cy - (len(lns) - 1) * line_h / 2 + 4
        for j, ln in enumerate(lns):
            svg_lines.append(
                f"<text x='{cx:.1f}' y='{start_ty + j * line_h:.1f}' text-anchor='middle' "
                f"font-family='Times, serif' font-size='12.5' fill='#111'>{html.escape(ln)}</text>"
            )
    svg_lines.append("</svg>")
    (FIG / f"{name}.svg").write_text("\n".join(svg_lines) + "\n", encoding="utf-8")

    # 2. Render crisp 300-DPI PNG via standalone TikZ + pdflatex + pdftoppm
    id_to_tex = {nid: f"n{i}" for i, nid in enumerate(node_ids)}
    tikz_nodes = []
    for nid, _ in nodes:
        cx, cy = pos_cm[nid]
        lns = [ln.replace("&", r"\&").replace("_", r"\_") for ln in label_map[nid]]
        lbl = r"\\".join(lns)
        tikz_nodes.append(
            f"  \\node[mod] ({id_to_tex[nid]}) at ({cx:.2f},{cy:.2f}) {{{lbl}}};"
        )
    tikz_edges = []
    for a, b in edges:
        if a in id_to_tex and b in id_to_tex:
            la, lb = layers[a], layers[b]
            if lb == la + 1:
                tikz_edges.append(f"  \\draw[dep] ({id_to_tex[a]}.south) -- ({id_to_tex[b]}.north);")
            elif lb > la + 1:
                bend = "bend right=18" if pos_cm[a][0] <= pos_cm[b][0] else "bend left=18"
                tikz_edges.append(f"  \\draw[dep] ({id_to_tex[a]}.south) to[{bend}] ({id_to_tex[b]}.north);")
            else:
                tikz_edges.append(f"  \\draw[dep, dashed] ({id_to_tex[a]}.north east) to[bend right=25] ({id_to_tex[b]}.south east);")

    pw_cm = max(14.0, (max(xs) - min(xs)) + box_w_cm + 2.0)
    ph_cm = max(8.0, (max(ys) - min(ys)) + 3.0)
    tex_src = "\n".join([
        r"\documentclass{article}",
        r"\usepackage[utf8]{inputenc}",
        r"\usepackage[T1]{fontenc}",
        r"\usepackage{lmodern}",
        f"\\usepackage[paperwidth={pw_cm:.2f}cm,paperheight={ph_cm:.2f}cm,margin=0.4cm]{{geometry}}",
        r"\usepackage{tikz}",
        r"\usetikzlibrary{arrows.meta}",
        r"\pagestyle{empty}",
        r"\definecolor{quotegreen}{RGB}{27,94,32}",
        r"\definecolor{quotebg}{RGB}{242,248,242}",
        r"\begin{document}",
        r"\centering\vspace*{\fill}",
        r"\begin{tikzpicture}[",
        f"  mod/.style={{draw=quotegreen, fill=quotebg, rounded corners=3pt, line width=0.8pt, "
        f"minimum width={box_w_cm:.2f}cm, minimum height=1.25cm, align=center, font=\\small}},",
        r"  dep/.style={-{Stealth[length=2.4mm,width=1.8mm]}, draw=quotegreen!85!black, line width=0.7pt}",
        r"]",
        *tikz_nodes,
        *tikz_edges,
        r"\end{tikzpicture}",
        r"\vspace*{\fill}",
        r"\end{document}",
    ])

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "fig.tex").write_text(tex_src, encoding="utf-8")
        subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "fig.tex"],
            cwd=tdp,
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.STDOUT,
        )
        png_base = FIG / name
        subprocess.run(
            ["pdftoppm", "-png", "-r", "300", "-singlefile", str(tdp / "fig.pdf"), str(png_base)],
            check=True,
        )
        from PIL import Image, ImageChops
        png_path = FIG / f"{name}.png"
        im = Image.open(png_path).convert("RGB")
        bg = Image.new("RGB", im.size, (255, 255, 255))
        bbox = ImageChops.difference(im, bg).getbbox()
        if bbox:
            pad = 24
            x0, y0, x1, y1 = bbox
            cropped = im.crop((max(0, x0 - pad), max(0, y0 - pad), min(im.width, x1 + pad), min(im.height, y1 + pad)))
            cropped.save(png_path, dpi=(300, 300))


def diagrams() -> None:
    if FIG.exists():
        for old in FIG.iterdir():
            if old.suffix in {".png", ".svg", ".dot"}:
                old.unlink()
    file_chapter = {m["file"]: m["chapter"] for m in MODULES}
    chap_edges: set[tuple[int, int]] = set()
    # The shared definitions module is imported by modules in several chapters
    # and itself imports modules from several chapters. Counting those edges
    # makes the chapter graph cyclic and collapses the overview into one
    # column whose arrows cross the labels. The overview therefore shows the
    # dependencies among the chapters' own modules; the shared module appears
    # in its chapter diagram.
    shared = "LambdaRhoCirc/StatementDefs.lean"
    for m in MODULES:
        if m["file"] == shared:
            continue
        for imp in imports_of(ROOT / m["file"]):
            dest = mod_to_file(imp)
            if dest == shared:
                continue
            if dest in file_chapter and file_chapter[dest] != m["chapter"]:
                chap_edges.add((m["chapter"], file_chapter[dest]))

    render_diagram(
        "overall-module-dependencies",
        [(str(c["id"]), f"{c['id']}. {c['title']}") for c in CHAPTERS],
        sorted((str(a), str(b)) for a, b in chap_edges),
    )

    for c in CHAPTERS:
        mods = [m for m in MODULES if m["chapter"] == c["id"]]
        files = {m["file"] for m in mods}
        if len(files) < 2:
            continue
        ns = [(m["file"], m["title"]) for m in mods]
        es = []
        for m in mods:
            for imp in imports_of(ROOT / m["file"]):
                dest = mod_to_file(imp)
                if dest in files:
                    es.append((m["file"], dest))
        render_diagram(c["figure"], ns, es)


def sanitize_listing(src: str) -> str:
    # Normalize rare characters not handled cleanly by pdfLaTeX listings
    repls = {
        "\u0175": "w_hat",   # ŵ
        "\u02c6": "^",       # ˆ
        "\u0304": "_bar",    # combining macron
        "\u1d34": "^H",      # ᴴ
        "\u2983": "{",       # ⦃
        "\u2984": "}",       # ⦄
        "\u00ed": "i",       # í
    }
    for k, v in repls.items():
        src = src.replace(k, v)
    return src.rstrip()


def listing_block(rel: str) -> str:
    body = sanitize_listing((ROOT / rel).read_text(encoding="utf-8"))
    return (
        f"\\leanlink{{{rel}}}\n"
        "\\begin{lstlisting}[style=leanbox]\n"
        + body
        + "\n\\end{lstlisting}\n"
    )


def quote_box(key: str | None) -> str:
    if not key:
        return ""
    q = QUOTES[key]
    return "\\begin{sourcequote}{" + q["cite"] + "}\n" + q["text"] + "\n\\end{sourcequote}\n"


def figure_block(name: str, caption: str) -> str:
    return (
        "\\begin{figure}[H]\\centering\n"
        f"\\adjustbox{{max width=\\textwidth,max height=0.68\\textheight}}{{\\includegraphics{{figures/{name}.png}}}}\n"
        f"\\caption{{{caption}}}\n"
        "\\end{figure}\n"
    )


def build_tex() -> None:
    check_catalog()
    diagrams()

    preamble = (ROOT / "scripts" / "tex_preamble.tex").read_text(encoding="utf-8")
    lstlean = (ROOT / "scripts" / "lstlean.tex").read_text(encoding="utf-8")
    preamble = preamble.replace("%%LSTLEAN_PLACEHOLDER%%", lstlean)

    abstract = (ROOT / "Writeup" / "abstract.tex").read_text(encoding="utf-8").strip()
    front = (ROOT / "Writeup" / "front.tex").read_text(encoding="utf-8").strip()

    parts = [
        preamble,
        "\\begin{document}",
        "\\begin{titlepage}",
        "\\centering",
        "\\vspace*{1.6in}",
        "{\\LARGE\\bfseries Formalization of lambda calculus with quantum let in Lean 4\\par}",
        "\\vspace{0.6in}",
        "{\\large Lars Warren Ericson\\par}",
        "\\vspace{0.15in}",
        "{\\normalsize Catskills Research Company\\par}",
        "\\vspace{0.35in}",
        "{\\normalsize December 2026\\par}",
        "\\vspace{0.35in}",
        "{\\normalsize\\textbf{Palomar: TBD}\\par}",
        "\\vfill",
        "{\\small Copyright \\textcopyright\\ 2026 Lars Warren Ericson. All rights reserved.\\par}",
        "\\end{titlepage}",
        "\\pagenumbering{roman}",
        "\\begin{abstract}",
        abstract,
        "\\end{abstract}",
        "\\clearpage",
        "\\tableofcontents",
        "\\listoffigures",
        "\\clearpage",
        "\\pagenumbering{arabic}",
        front,
        "\\section{Library Root}",
        figure_block(
            "overall-module-dependencies",
            "Import dependencies among the six chapters of the formalization (arrow $A \\to B$ means $A$ imports $B$).",
        ),
        "\\ai",
        "The root barrel file imports and re-exports every module of the formalization, exposing the syntax, "
        "quantum linear algebra, operational and denotational semantics, metatheory, protocol examples, and "
        "circuit operational semantics under the top-level \\texttt{LambdaRhoCirc} library.",
        listing_block("LambdaRhoCirc.lean"),
    ]

    for c in CHAPTERS:
        parts.append(f"\\section{{{c['title']}}}")
        if c["id"] == 6:
            parts.append(r"\label{sec:circuit-operational-semantics}")
        mods = [m for m in MODULES if m["chapter"] == c["id"]]
        if len(mods) >= 2:
            parts.append(
                figure_block(
                    c["figure"],
                    f"Module import dependencies for {c['title']} (arrow $A \\to B$ means $A$ imports $B$).",
                )
            )
        for m in mods:
            parts.append(f"\\subsection{{{m['title']}}}")
            parts.append(quote_box(m.get("quote")))
            parts.append("\\ai")
            parts.append(m["body"])
            parts.append(listing_block(m["file"]))

    parts.extend([
        "\\bibliographystyle{plain}",
        "\\bibliography{references}",
        "\\end{document}",
        "",
    ])

    (ROOT / "arxiv.tex").write_text("\n\n".join(parts), encoding="utf-8")
    print(f"Wrote arxiv.tex covering {len(MODULES)} modules + LambdaRhoCirc.lean")


if __name__ == "__main__":
    build_tex()
