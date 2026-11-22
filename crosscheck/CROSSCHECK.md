# C++ (fast4.cpp) vs. Lean definitions (Reduction.lean) -- cross-check, 2026-11-22

`literal.cpp` transcribes Orth0, R1, RInj, R4, IsRow, Compat, Star of `Plane18/Reduction.lean`
clause by clause (brute force, parametric in P). `pairs17.cpp` re-checks fast4's `pairdump` output.

## p = 7 (all 19 normalised orthomorphisms, exhaustive row enumeration 7^6)
Compared with `fast4.cpp -DP=7`: row sets of every bucket (1,c) (133 files), number of rows,
number of compatible pairs (edges), number of surviving rows, Star true/false.
Result: identical in all 19 nets (`Star` fails for 5 of them, holds for 14).

## p = 17 (theta = 2x, `fast4 pairdump`)
268 row pairs (all 28 truly compatible pairs found by C++, plus 240 sampled incompatible ones from
the 747M pairs of buckets (1,0) x (1,1)). All 532 distinct rows satisfy the literal IsRow with the same u1,u2;
the literal Compat agrees with C++ compat on all 268 pairs.

## Not covered
- Completeness of fast4's row generation at p = 17 (that it produces *every* IsRow row) is tested
  only at p = 7 (p = 5 has no rows; p >= 11 is too large for brute force). At p = 17 it rests on the
  paper's independent re-implementations (code/verification/indep*.cpp, mine17b.cpp).
- The class representatives and the covering of all G-classes are not touched.
- Only one class was used at p = 17: theta = 2x, the representative of the class of size 3.
