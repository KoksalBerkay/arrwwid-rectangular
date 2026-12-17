# Optimal fragmentation of spatial scans with rectangular tiles

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007) · [Zenodo DOI 10.5281/zenodo.25362638](https://doi.org/10.5281/zenodo.25362638) · [GitHub](https://github.com/KoksalBerkay/arrwwid-rectangular)

A geometric scan orders a region so that a ball can be read as a few contiguous
pieces. The **Arrwwid number** is the fewest pieces needed in the worst case
while keeping the total geometric volume read within a constant factor of the
ball's volume. The paper proves that the best number is **four in 3D**, and
**$d+1$ in every dimension $d \ge 2$**. Neither convexity nor even a tiling is needed
for the lower bound on continuous volume-parameterized curves. The upper
construction uses axis-aligned boxes, finitely many rules, and a continuous
scan. This addresses the two questions in Haverkort's 2010 preprint / 2011
journal paper, §§4.2 and 7, and the continuous formulation repeated at
Dagstuhl in March 2013, §3.15.

## Read and reproduce

- **Paper:** [paper/Denktas - Optimal fragmentation of spatial scans with rectangular tiles.pdf](paper/Denktas%20-%20Optimal%20fragmentation%20of%20spatial%20scans%20with%20rectangular%20tiles.pdf); editable AMS LaTeX in
  [paper/arrwwid.tex](paper/arrwwid.tex). The gate figure is defined in the TeX source.
- **Lean 4:** [ArrwwidCore.lean](ArrwwidCore.lean), using only Lean 4.36.0's
  built-in `Init` library (axiom audit recorded in [AXIOMS.txt](AXIOMS.txt)). It checks the general arithmetic and discrete
  arguments, not an end-to-end formalization of the continuous theorem.
- **Exact implementation and regression:** [verify.py](verify.py), Python
  3.10+ standard library. The function `cover_ball` returns exact rational
  scan intervals for a rational Euclidean ball contained in the unit cube.
- **Audit scope:** [VERIFICATION.md](VERIFICATION.md).

With Lean 4.36.0 on `PATH` (or set `LEAN` to its executable) and Python 3.10+:

    ./check.sh

To rebuild the PDF with a local Tectonic install, or with a TeX Live
installation including AMS, Latin Modern, TikZ, and `hyperref`:

    ./build-paper.sh

No external service is needed for Lean or the exact checker. TeX dependencies
are not vendored. This package reports no external peer review.

## What the result does not say

The constant-factor volume bound is large in this explicit construction.
No point-count, disk-performance, benchmark, practical constant, or
single-shape uniform-tiling guarantee is claimed. See the paper's scope
section before interpreting the result as a production indexing method.
