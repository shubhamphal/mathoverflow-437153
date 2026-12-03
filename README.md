# mathoverflow-437153

Lean 4 formalization resolving [MathOverflow question 437153](https://mathoverflow.net/questions/437153)
(posed by Daniel Sebald on December 24, 2022) in the negative: hyperbolic 4-space
admits no locally finite face-to-face convex honeycomb whose cells are regular
5-cells `{3,3,3}` and regular 600-cells `{3,3,5}` and whose vertex figures are
congruent to the snub 24-cell `s{3,4,3}`, even without assuming uniformity, fixed
chirality, or a common edge length. The development also classifies all `k`-fold
24-cell partial diminishings `k-pd{3,3,3,5}` (`0 <= k <= 6`), refutes 24-cell-linked
6-colorings of `{3,3,3,5}`, and constructs `{3,3,3,5}` explicitly in the hyperboloid
model of hyperbolic 4-space.

## Main Declarations

All declarations live in namespace `Mathoverflow437153` in `Mathoverflow437153.lean`:

- `not_mathoverflow_437153`: nonexistence of a convex uniform tiling of hyperbolic
  4-space by regular 5-cells and regular 600-cells with snub 24-cell vertex figures.
- `not_exists_fiveCell_sixHundredCell_honeycomb`: uniformity-free nonexistence of any
  convex 5-cell-600-cell honeycomb with snub 24-cell vertex figures and arbitrary
  cell edge lengths and vertex chiralities.
- `fiveCellDihedral_strictAnti`, `sixHundredCellDihedral_strictAnti`,
  `snub24_holonomy_unique_edgeLength`, `regular_polytope_dihedral_realization`:
  supporting-normal realization and strict decrease of the hyperbolic 5-cell and
  600-cell dihedral angles, with unique simultaneous ridge-holonomy edge length
  `arcosh(2 + sqrt 5)` where the dihedral angles equal `2 * pi / 5` and `4 * pi / 5`.
- `sixHundredCell_five_colorings`: cardinalities of `{3,3,5}` (120), `{3,4,3}` (24),
  and `s{3,4,3}` (96), classification of the 25 inscribed 24-cells and 10 chiral
  5-colorings, `k`-diminished complements of size `120 - 24 * k`, and equitable
  proper 4-coloring of the icosahedral vertex link.
- `sixHundredCell_corona_threshold`: sharp `5, 5, 1, 0` count of vertex-star-dual
  compatible inscribed-24-cell assignments on cliques of size `1, 2, 3, 4` in `{3,3,5}`.
- `exists_order_five_five_cell_honeycomb`: explicit arithmetic `[3,3,3,5]` Coxeter
  Dirichlet-Voronoi construction of the regular order-5 5-cell honeycomb `{3,3,3,5}`.
- `partial_diminishing_3335_iff`, `not_exists_six_coloring_3335`: for `0 <= k <= 6`,
  a `k`-fold 24-cell partial diminishing of `{3,3,3,5}` exists if and only if
  `k = 0` or `k = 6`, and `{3,3,3,5}` admits no 24-cell-linked 6-coloring.

The companion exposition is in `paper/mathoverflow_437153.pdf` (LaTeX source in
`paper/mathoverflow_437153.tex`), and repository metadata is in `formalization.yaml`.

## Building

Requires Lean `v4.35.0-rc2` (via `elan`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Challenge-solution verification is configured in `comparator.json` against
`Challenge.lean` and `Solution.lean`.

## Authors and License

Authors: Shubham Milind Phal and Gemini (Google DeepMind).
Licensed under Apache-2.0 (see `LICENSE`).
