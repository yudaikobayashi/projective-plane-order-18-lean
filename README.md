# Lean formalisation for projective planes of order 18 (work in progress)

Lean 4 / Mathlib. Partial formalisations of three companion papers:

| Folder | Paper |
|---|---|
| `Plane18/*.lean` (top level) | [projective-plane-order-18-no-collineation-17](https://github.com/yudaikobayashi/projective-plane-order-18-no-collineation-17): no collineation of order 17 |
| `Plane18/SmallWords/` | [projective-plane-order-18-small-words](https://github.com/yudaikobayashi/projective-plane-order-18-small-words): small words in the binary code |
| `Plane18/Partial/` | [projective-plane-order-18-collineation-constraints](https://github.com/yudaikobayashi/projective-plane-order-18-collineation-constraints): constraints on collineations of orders 5, 19, ... |

**Incomplete.** Not peer reviewed.

- Order 17: the Lean theorem `no_collineation_of_search_reps` assumes the result of the computer search (if the search finds no solution, no such collineation exists). Not in Lean: the search itself, the coverage of all symmetry classes by the 58,161 representatives (including that the group used by `orth.cpp` is the one generated in `Symmetry.lean`), and the match between the C++ programs and the Lean definitions (partial cross-check in `crosscheck/`).
- `Partial/`: individual lemmas and propositions; some statements take quoted results (group theory, computations) as hypotheses, as stated in each file's header.

Build: `lake exe cache get && lake build`.
