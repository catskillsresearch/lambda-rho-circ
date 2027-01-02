#!/usr/bin/env python3
"""Build the Hexagon package lambda-rho-circ-hexagon.zip.

The package is compiled with pdfLaTeX and BibTeX, without shell escape.
Listings are inlined, figures are flat PNG files, and license files go
under anc/. The archive has at most 99 files and no file larger than 4 MiB.
"""
import re
import shutil
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "arxiv.tex"
OUT = ROOT / "hexagon"
MAIN = "lambda_rho_circ.tex"
ZIP = ROOT / "lambda-rho-circ-hexagon.zip"
FIG_RE = re.compile(r"(\\includegraphics(?:\[[^\]]*\])?\{)figures/([^}]+\.png)\}")


def main() -> int:
    if not TEX.is_file():
        raise SystemExit("arxiv.tex not found; run scripts/build_pdf.sh first")
    tex = TEX.read_text(encoding="utf-8")
    figs: list[str] = []

    def fig(m: re.Match) -> str:
        if m.group(2) not in figs:
            figs.append(m.group(2))
        return m.group(1) + m.group(2) + "}"

    tex, n_fig = FIG_RE.subn(fig, tex)
    for bad in ("figures/", "lean-listings/", "\\lstinputlisting", "\\input{", "\\include{"):
        if bad in tex:
            raise SystemExit(f"unresolved external reference left in tex: {bad}")

    if OUT.exists():
        shutil.rmtree(OUT)
    OUT.mkdir()
    (OUT / MAIN).write_text(tex, encoding="utf-8")
    for name in figs:
        shutil.copy2(ROOT / "figures" / name, OUT / name)
    shutil.copy2(ROOT / "references.bib", OUT / "references.bib")
    (OUT / "anc").mkdir()
    shutil.copy2(ROOT / "LICENSE-lstlean.txt", OUT / "anc" / "LICENSE-lstlean.txt")

    files = sorted(p for p in OUT.rglob("*") if p.is_file())
    if len(files) > 99:
        raise SystemExit(f"{len(files)} files exceeds Hexagon's limit of 99")
    for p in files:
        if p.stat().st_size > 4 * 1024 * 1024:
            raise SystemExit(f"{p.name} is larger than 4 MiB")
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p, p.relative_to(OUT).as_posix())
    # Remove temporary hexagon staging directory so repo stays clean
    shutil.rmtree(OUT)
    print(f"flattened {n_fig} figure references ({len(figs)} PNGs)")
    print(f"wrote {ZIP.name} ({ZIP.stat().st_size} bytes, {len(files)} files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
