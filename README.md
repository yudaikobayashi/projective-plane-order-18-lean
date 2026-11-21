# plane18-lean

Lean 4 / Mathlib formalisation of the argument that a projective plane of order 18 has no
collineation of order 17 (see `finite-projective-plane-order-18`, `paper/main.tex`).
Private working notes; nothing here is published.

Status: all files compile, **no `sorry`**, axioms `propext`, `Classical.choice`, `Quot.sound` only.
`PLAN_AND_LOG.md` has the plan and a dated log.

## What is proved

| Paper | Lean | Statement |
|---|---|---|
| Norm-parity lemma | `NormParity`, `OrbitMatrix`, `OrbitGram`, `NormParityGeom` | `norm_parity_algebraic` (matrices over `O_K`, `K = Q(zeta_p)`), `orbMat_gram` (the orbit matrix satisfies `conj(A)^T A = n I`), `norm_parity` (`r * v_q(n)` is even) |
| Homology case | `Reps`, `Homology`, `Order17` | `no_f20`: a collineation of order 17 of a plane of order 18 has not exactly 20 fixed points |
| Fixed structure | `Collineation`, `FixedStructure`, `Triangle` | `fixedPts_card_eq_three`; `triangle_structure` (the 3 fixed points form a triangle, the only fixed lines are its sides). Bruck's subplane theorem is **not** used: a fixed line carries 2 or 19 fixed points. |
| Orbit structure | `OrbitStructure` | `S_k`, `V_k` are single orbits of length 17; 289 general points/lines; 17 general orbits each |
| Coordinates, identities (I)-(VI) | `Coords`, `Identities` | `ident_I` ... `ident_VI_same`, proved from the plane axioms |
| Normal form | `Gauge` | `exists_normal_coords` |
| Rows, compatibility, reduction | `Reduction`, `ReductionProof` | `isRow_rowFun`, `compat_rows`, `bucket`, and **`no_collineation_of_search`**: if the search statement `Star theta` holds for all normalised orthomorphisms (`SearchHypothesis`), no collineation of order 17 exists |

## What is not proved

- The computer search itself (`SearchHypothesis`). The exhaustive search of the paper checked one
  representative of each of the 58161 classes; passing from representatives to all normalised
  orthomorphisms uses the symmetry proposition of the paper, which is not formalised here.
- Whether the C++ programs implement exactly `Star` as defined in `Reduction.lean` is not
  checked by Lean (the independent re-implementations of the paper address this).
- The existence of a plane of order 18 is of course untouched.

Build: `lake exe cache get && lake build`.
