# Plan and log (plane18-lean)

Goal: formalise, piece by piece, the argument that a projective plane of order 18 has no
collineation of order 17 (`finite-projective-plane-order-18`, `paper/main.tex`). Not the computation.

Rules: CPU low (Idle priority, few threads, no parallel builds). Do not push anywhere without being
told. Commit locally with the noreply identity; each commit message ends with
`Co-Authored-By: Claude Sonnet 5.5 <noreply@anthropic.com>`. Write files with the Edit/Write tools
(python/sed in this environment mangle backslashes in LaTeX, not an issue for Lean files).
Build: `export PATH="$HOME/.elan/bin:$PATH"; lake build Plane18`. Single files: `lake env lean <file>`.
After each finished piece: `#print axioms`, `grep -c sorry`, commit, add a line to the log below.

## Roadmap (order)

1. `Plane18/Plane.lean`: finite projective plane of order `n` (points, lines, incidence; `n^2+n+1` points, `n+1` per line,
   two points on exactly one line, two lines meet in exactly one point); the incidence matrix `N` with `N N^T = n I + J`.
2. `Plane18/Collineation.lean`: collineation (bijection of points and lines preserving incidence); prime order `p`;
   Lemma `orbits` of the paper (orbit lengths 1 or p; `f = n^2+n+1 mod p`; fixed lines carry `n+1 mod p` fixed points;
   equal numbers of fixed points and fixed lines; line through two fixed points is fixed).
3. Fixed structure (Theorem `fixed` of the paper): quadrangle lemma / no-quadrangle lemma; `f in {3,20}` for `n=18,p=17`
   (uses Bruck's subplane bound `m^2 <= n`, a quoted fact: take it as a hypothesis).
4. Orbit matrix `A_ab = sum_k zeta^k N[x_a, sigma^k y_b]` and `A^* A = n I_r` (needs the Hermitian-form computation).
   Then combine with `no_odd_size` for the homology case (`f = 20`, `r = 19`).
5. (Hard) triangle case: coordinates, normal form, reduction to orthomorphisms of Z/17. Only after 1-4.

## Log

- 2026-11-22: `NormParity.lean` (algebraic core of the norm-parity lemma) and `Order17.lean` (`no_odd_size`) done, no sorry.
- 2026-11-22: Plane.lean (definition, N N^T = nI+J), Collineation.lean (f ≡ v mod p; fixed points on a fixed line ≡ n+1; #fixed points = #fixed lines), no sorry.
- 2026-11-22: OrbitMatrix/OrbitGram/NormParityGeom: given OrbitData (representatives of the r non-fixed orbits of points and lines), conj(A)^T A = n I and the full norm-parity lemma norm_parity (r * v_q(n) even) for Q(zeta_p), no sorry. Next: existence of OrbitData (with r = (v-f)/p) and the corollary for f = 20.
- 2026-11-22: Reps.lean (existence of orbit representatives, r*p + f = |alpha|), Homology.lean: collineation_norm_parity and no_f20 (a collineation of order 17 of a plane of order 18 cannot have exactly 20 fixed points). No sorry. Next: fixed structure theorem f in {3,20} (quadrangle / subplane, Bruck bound as hypothesis).
- 2026-11-22: FixedStructure.lean: no fixed quadrangle (n=18,p=17, without Bruck's theorem: fixed lines carry 2 or 19 fixed points), side_cover, exists_line_point, and fixedPts_card_eq_three: a collineation of order 17 (sigma.toP != 1) of a plane of order 18 has exactly 3 fixed points. No sorry. Next: triangle structure (3 fixed points form a triangle; sides are the only fixed lines; 2 fixed points per side), then coordinates / normal form (paper Section triangle).
- 2026-11-22: Triangle.lean: triangle_structure (3 fixed points form a triangle; fixed lines are exactly its 3 sides; each side has 2 fixed points). No sorry. Next: orbit structure lemma (S_k, V_k, 17 general point orbits / line orbits) via a restricted Reps on the subtype of general points.
- 2026-11-22: OrbitStructure.lean: Tri (packaged triangle), nonempty_tri, S_k and V_k single orbits, 289 general points/lines, general orbit representatives (17 each). Plan: Coords.lean = coordinates (i,X), H_{j,y}, (k,z), V_{k,w}, f_ij, s^k_j, u^k_i and (I1)-(I4); then Prop inc (I)-(VI); normal form; rows/compat; conditional reduction theorem (the computer search as an explicit hypothesis).
- 2026-11-22: Identities.lean: incidence tables in coordinates and (I)-(VI) of the paper (ident_I, ident_II(_ne), ident_III(_ne), ident_IV, ident_V(_distinct,_ne), ident_VI(_distinct,_ne,_same)), proved from the plane axioms; no sorry. Plan: (1) gauge: reindexed Coords with s^0_j=0, u^0_i=0, and theta(0)=0 (via shifting v_k); (2) abstract definitions Orth0, Rows(theta), Compatible; (3) properties of rows/compat from (I)-(VI); (4) conditional theorem: if the computer search statement (star) holds for all normalised orthomorphisms theta, then no plane of order 18 has a collineation of order 17. Symmetry (class reduction) not planned.
- 2026-11-22: Gauge.lean (reindexed coordinates; exists_normal_coords), Reduction.lean (definitions Orth0, IsRow, Compat, Star, SearchHypothesis), ReductionProof.lean (theta is a normalised orthomorphism; rows satisfy R1-R4; any two rows are compatible; bucket lemma; no_collineation_of_search: SearchHypothesis -> no collineation of order 17 in a plane of order 18). No sorry. NOT formalised: symmetry (class reduction under G; SearchHypothesis is stated for all normalised orthomorphisms) and the computation itself.
- 2026-11-22 05:48: Symmetry.lean: Tri.perm/Coords.perm (relabelling vertices), Realizable closure under translations, scalars (sigma^m), the two transpositions; GStep/GEqv/graph/SearchOnReps; no_collineation_of_search_reps: if (star_theta) holds for a set R of representatives meeting every G-class of normalised orthomorphisms, there is no collineation of order 17. No sorry. Remaining unformalised: the search itself and the claim that the 58161 listed representatives cover all G-classes (both computer-verified in the paper), and the match between Reduction.lean definitions and the C++ code.

## Findings of the formalisation (2026-11-22)

- No error was found in the paper's norm-parity lemma, the fixed-structure argument, the incidence
  identities (I)-(VI), the normal form, the definitions of Rows/Compat, or the symmetry
  proposition: all were formalised as stated (the Lean definitions in `Reduction.lean` follow the
  paper's (R1)-(R4), (C1), (C2)).
- Bruck's subplane theorem (quoted fact Q2 of the paper) is not needed for `n = 18`, `p = 17`: a fixed
  line carries `2` or `19` fixed points (congruence mod 17), and a fixed quadrangle forces every fixed
  line to carry `19` fixed points, hence the identity (`no_fixed_quadrangle`).
- Untested impression (not checked, the Lean files are specific to `p = 17`, `n = 18`): the argument seems to
  use only that `p` is prime and `n = p + 1`, apart from numerical facts (`2` has order `8` mod `17`,
  `v_2(18) = 1`, `r = 19`).
- What remains outside Lean: the computer search (`Star theta` for the 58161 representatives, and the
  statement that they meet every `G`-class), and the match between `Reduction.lean` and the C++ code.
- 2026-12-07: Partial/Invariant.lean (paper Section 10): card_invariant_modEq (invariant set ≡ its fixed points mod p), card_mul_choose_le, entry_le_four (K_kj ≤ 4), no_invariant_subplane_19 (Prop nosub19, Bruck as hypothesis BruckProperty), odd_type_invariant_ge_35 (Prop odd7, Bruen as hypothesis BruenProperty). No sorry. Not done: Lemma R343 (group ring / characters).
- 2026-12-07: Partial/OrbitDecomp.lean: orbit/tactical-decomposition framework for a collineation of prime order (orb, orbits; orbit length 1 or p; orbit-matrix entries orbK/orbK' well defined; |M| K = |O| K'; row/column sums n+1, and n+1 − #fixed over the long orbits; Gram identity ∑_M K'·K = |O'| + n[x∈O']). orbit_meet_le_four / orbK_le_four: K_kj ≤ 4 derived from σ^19 = 1 directly (no assumed "19 lines meeting a 19-set"). No sorry.
- 2026-12-07: Partial/R343.lean: Lemma R343 fully formalised (no_group_ring_solution: no D ∈ ℤ[H], |H| = 343, with D D^(-1) = 18 + Ĥ). Proof differs from the paper: abelian quotient H or H/Z(H) (order 49) instead of H/H'; the mod-3 step uses Frobenius in 𝔽₃[Q] (3^147 ≡ -1, 3^294 ≡ 1 mod 343, so E^(-1) = E^(3^147) and 𝔽₃[Q] is reduced) instead of characters and inertness of 3 in ℚ(ζ_{7^k}). No sorry, standard axioms only.
- 2026-12-08: Partial/TDelta.lean (tdelta19 notes, Theorem D, combinatorial part). Abstract setting π : ZMod q → Perm α, T_δ = {π_{x+δ}π_x⁻¹ : x, x+δ ≠ 0}, all T_δ sharply transitive. lemmaA (q prime: one T_δ a subgroup C ⇒ every T_ε = C); H0_eq_H (Lemma A' group core: degree-sum-0 words generate H when q prime, |α| < q; via t = (t^q)^a by Bezout with |α|!); lemmaB (q = 19, α = ZMod 17: all T_δ elements affine ⇒ every T_δ = translation group; slope homomorphism forces c^19 = 1 = c^16); theoremD (H ⊇ A_17, with hypotheses: Burnside + 2-transitive groups of degree 17 as `hClass`, part C (not in PΓL(2,16), computer) as `hC`, the geometric contradiction after Lemma A (homology of order 17 vs Aut = C19) as `hGeom`). No sorry. Not formalised: the PΓL(2,16) computation, the geometry of A' (H = group of projectivities) and of A's contradiction.
- 2026-12-08: Partial/Order5/W28.lean (order-5 collineation, shapes_hand + verify3 notes): the two weight-28 reduced invariant words are impossible, stated for an abstract configuration O5Data (π₀ = projective plane of order 3, words f, matrix B, classes g at fixed points, class→label bijections lab) whose fields are (F1), (F2), (F3), (T1), (T3), (T4), (T5), and ReducedWord (A, J, y, U, ε with ε = |J| mod 2, weight ≡ 0 mod 4, the π₀-line, pencil (T2) and exterior-line (T6) parities). no_three_lines_one_orbit (|J| = 3, |U| = 1; contains J = triangle, a = 7) and no_empty_three_orbits (J = ∅, |U| = 3). No sorry, standard axioms. Proofs simplified: shape 1 needs only ρ ≤ τ pointwise (decide over the local class patterns) plus a pointwise inequality on the words (no case split on k, no triangle hypothesis); shape 2 gets β = {4,4,4,2,2,2} and Σ_{β=4}B_i = 4, Σ_{β=2}B_i = 2 from Σβ = 18, Σβ² = 60, Σβ B_i = 20 (no (C)/(Z) case split). Not formalised: derivation of the O5Data fields from the plane.
- 2026-12-08: Partial/Order5/Duality.lean (shapes_hand3 Theorem 1, linear-algebra core): finrank_inf_supp_eq (self-dual C ⊆ ι → F w.r.t. the dot product, |K| = |Kᶜ| ⇒ dim(C ⊓ supp K) = dim(C ⊓ supp Kᶜ)), finrank_W_eq (W ≃ C_K, surjection C_{Kᶜ} → R with 1-dim kernel ⇒ dim W = 1 + dim R), card_W_eq (over ZMod 2: |W| = 2|R|). No sorry, standard axioms. Not formalised: identification of W, R_U and the map with the plane.
- 2026-12-08: Partial/Order5/Mod3.lean + Cois.lean (paper paragraph "The form BᵀB modulo 3"; notes bdisc, bdiscV). Hypotheses: only (F2), the diagonal (BᵀB)_ee = 10 (derived from (F3) for O5Data), |L0| = 13 and, for Cor. o5W19, |X| = 27 (cardinalities taken as hypotheses). Formalised: gram_mod3 (G ≡ J + u1ᵀ + 1uᵀ + FFᵀ over 𝔽₃, labels via Fin.val); form_eq (on 1^⊥, xᵀGy = (Fᵀx)·(Fᵀy)); formRank_le (r = dim 1^⊥/rad ≤ 13); det_gram_eq_one (Prop o5mod3, disc: if r = 13 every family that is a basis of 1^⊥ modulo the radical has Gram determinant 1, and such a family exists). Cois.hyperbolic (Lemma o5cois, coisotropic case only: W^⊥ ⊆ W, k = dim W^⊥, z a basis of W mod W^⊥ ⇒ |X| = r + 2k and (-1)^k det(z·z) is a square; proof via the basis z, y+2w, y−2w with Gram diag(Gram z, I, −I)); transfer (basis of 1^⊥ mod rad ↦ basis of W = B(1^⊥) mod W∩W^⊥, same Gram); Corollary o5W19 in full: not_coisotropic and finrank_W_le (dim W ≤ 19), also for O5Data. "disc" is formalised as the Gram determinant of a basis modulo the radical (no quadratic-form classification used). No sorry, standard axioms. Not formalised: the general identity disc N = (−1)^k disc P (non-coisotropic case), the dual statement for BBᵀ, and Theorem o5sym (Jordan blocks of unipotent isometries). Order5 files are not imported by Plane18.lean (build them with `lake build Plane18.Partial.Order5.Cois`).
