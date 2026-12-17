# Verification record

The paper states the mathematics; the code records which pieces are
independently reproducible. Finite examples below are additional checks,
not substitutes for the dimension-independent argument.

| Component | Evidence in this package |
| --- | --- |
| Existence and least choice of an integer grid point with the prescribed phase; both exact cut bands; oddness and exclusion of a coarser grid coordinate | Lean: `phasePoint_least`, `cut_bands`, `cut_phases`, `fresh_from_coarser` |
| Distinct transverse phase digits for nearby separated boxes; range/injectivity of the base-32 code; finite-state residues and translation | Lean: `transverse_colors`, `codes_of_same_cut`, `code_range`, `same_code_same_digits`, `floor_color_period`, `phasePoint_translation`. The core encodes the digit sequence least significant first; reverse the axis sequence to match the paper/Python convention. |
| Width invariant, termination bound per axis, and ordered opposite-corner gates in both directions | Lean: `slab_widths`, `two_splits_suffice`, `gates_forward`, `gates_reverse` |
| One lattice coordinate per short interval; intersected-slab count and the finite split-tree induction with unique hit axes; separated visits sharing a fragment must bridge a gap | Lean: `lattice_unique_coordinate`, `interval_crossings`, `at_most_d_plus_one_axes`, `fin_pigeonhole`, `gap_bridge` |
| Full small-depth split geometry, exact gate agreement, volume identities, phase/state reconstruction, pairwise conflicts on equal cut coordinates, and query tests | Python regression and exact rational routing (`verify.py`) |
| Continuous and ordered-scan lower bounds; point and volume geometry linking the finite lemmas to the spatial model; finite-rule tiling and exact-volume continuous limit | Complete manuscript arguments. The topological cube-cover lemma, Baire/measure steps, geometric assembly, and infinite limit are **not** end-to-end Lean-verified. |

## Local proof build

Lean **4.36.0** (`arm64-apple-darwin24.6.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release), using only `Init`. The
build runs 21 named transitive axiom audits (recorded in `AXIOMS.txt`). All dependencies are subsets
of `propext`, `Classical.choice`, and `Quot.sound`; no admitted proofs, new
axioms, or warning messages. The `check.sh` script rejects a different audit
count and any dependency outside that list.

## Exact regression counts

| Dimension | Depth | Leaves checked | Distinct axis-coordinate pairs | Cube queries | Peak hit leaves |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 13,143 | 10,968 | 1,600 | 3 |
| 3 | 2 | 24,389 | 17,177 | 3,000 | 4 |
| 4 | 1 | 6,561 | 6,560 | 2,000 | 5 |

The finite regression uses integer coordinates, exact volumes, and
corner-centered test cubes. It also tests 75 rational Euclidean ball
routes independently of those 6,600 cube queries.
