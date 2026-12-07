# rubiks-cube-two-phase

A Rubik's cube solver written by hand from Herbert Kociemba's two-phase
algorithm description. It solves a set of 10 scrambled cubes in one run
(`node main.ts`, reading `/input/<id>/cube.txt`, writing
`/output/<id>/solution.txt`), within a 60-second wall budget.

Phase 1 drives the cube into the subgroup G1 (all edges and corners oriented
and the middle-slice edges inside the slice) using the twist (2187), flip
(2048) and slice (495) coordinates, with BFS pruning tables over the three
coordinate pairs. Phase 2 solves inside G1 with the moves U, U2, U', D, D2,
D', R2, L2, F2, B2, using corner permutation (40320), edge permutation
(40320) and slice permutation (24), with BFS pruning tables over the two
coordinate pairs. All tables are computed at runtime from the cubie move
definitions, so the repository ships no lookup data.

The search is budgeted by node count only -- it never reads the clock -- so
two runs produce byte-identical output.
