# Lean formalisation (work in progress)

Lean 4 / Mathlib. Partial formalisation of `paper/main.tex`: a projective plane of order 18 has no collineation of order 17.

**Incomplete.** The Lean theorem `no_collineation_of_search_reps` assumes the result of the computer search: if the search finds no solution, no such collineation exists.

Not in Lean: the search itself, the coverage of all symmetry classes by the 58,161 representatives (including that the group used by `orth.cpp` is the one generated in `Symmetry.lean`), and the match between the C++ programs and the Lean definitions (partial cross-check in `crosscheck/`).

Build: `lake exe cache get && lake build`.
