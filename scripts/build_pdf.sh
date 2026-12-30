#!/usr/bin/env bash
# Build LambdaRhoCirc.pdf from the writeup sources.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "==> Assembling arxiv.tex, listings, and dependency diagrams"
python3 scripts/build_writeup.py

echo "==> Compiling PDF (pdfLaTeX + BibTeX)"
command -v bibtex >/dev/null || { echo "BibTeX is required" >&2; exit 1; }
test -s references.bib || { echo "Missing references.bib" >&2; exit 1; }
rm -f arxiv.aux arxiv.out arxiv.toc arxiv.bbl arxiv.blg arxiv.lof arxiv.log
start=$(date +%s)
pdflatex -interaction=nonstopmode -halt-on-error arxiv.tex >/tmp/lrc-latex1.log
bibtex arxiv >/tmp/lrc-bibtex.log
pdflatex -interaction=nonstopmode -halt-on-error arxiv.tex >/tmp/lrc-latex2.log
pdflatex -interaction=nonstopmode -halt-on-error arxiv.tex >/tmp/lrc-latex3.log
end=$(date +%s)

if grep -Eq 'Citation .* undefined|There were undefined citations|There were undefined references' arxiv.log; then
  echo "ERROR: undefined citations or references in arxiv.log" >&2
  grep -E 'Citation .* undefined|There were undefined|Warning.*Reference' arxiv.log >&2
  exit 1
fi

mv arxiv.pdf LambdaRhoCirc.pdf
pages=$(pdfinfo LambdaRhoCirc.pdf | awk '/^Pages:/ {print $2}')
echo "==> Built LambdaRhoCirc.pdf ($pages pages) in $((end - start))s"
