#!/bin/sh
set -eu
cd "$(dirname "$0")/paper"
: "${SOURCE_DATE_EPOCH:=1797552000}"
export SOURCE_DATE_EPOCH
if command -v tectonic >/dev/null 2>&1; then
    tectonic --keep-logs arrwwid.tex
else
    pdflatex -interaction=nonstopmode -halt-on-error arrwwid.tex
    pdflatex -interaction=nonstopmode -halt-on-error arrwwid.tex
fi
mv arrwwid.pdf "Denktas - Optimal fragmentation of spatial scans with rectangular tiles.pdf"
rm -f arrwwid.aux arrwwid.log arrwwid.out
