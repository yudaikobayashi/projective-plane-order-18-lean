import Mathlib

/-!
# Character-level equations `X X* = 18 I` (paper, Proposition `prop:char`)

Applying a non-trivial character of `⟨σ⟩` (`σ` of prime order `p ∈ {5, 7, 19}`) to the group-ring
incidence matrix gives `X ∈ M_m(ℤ[ζ_p])` with `X X* = 18 I`. Over `R = ℤ₃[ζ_p]` (a discrete
valuation ring with uniformizer `3`, as `3` is a primitive root mod `p`) the paper shows:

(a) the elementary divisors of `X` are `1^a 3^(m-2a) 9^a`;
(b) every such type occurs.

Formalised here.
* `three_primitive_root`: `3` has order `p - 1` modulo `p = 5, 7, 19`.
* `smith_inverse`: if `X = U diag(3^(e_i)) V` (`U`, `V` invertible, `R` a domain, `3 ≠ 0`, `3` not
  a unit, witnessed by `κ : R →+* k` to a field with `κ 3 = 0`) and `X Y = 9 I`, then all
  `e_i ≤ 2` and `V Y U = diag(3^(2-e_i))`, i.e. `9 X⁻¹` has exponents `2 - e_i`.
* `rank_map_ringEquiv`: rank is invariant under a field automorphism applied entrywise.
* `char_a` (Proposition `prop:char` (a)): with a ring endomorphism `c` of `R` (complex conjugation)
  compatible with a field automorphism `τ` of `k` (`κ ∘ c = τ ∘ κ`), `2` a unit in `R`, and
  `X (X.map c)ᵀ = 18 I`: all `e_i ≤ 2` and `#{i : e_i = 0} = #{i : e_i = 2}`. The proof compares
  `rank κ(X) = #{e_i = 0}` and `rank κ(9 X⁻¹) = rank κ(X* / 2) = #{e_i = 2}`.
  The Smith form `X = U diag(3^(e_i)) V` itself (existence over the DVR `R`) is a hypothesis.
* (b): `block_mul_star` (a `2 × 2` block `[[x, y], [-ȳ, x̄]]` with `x x̄ + y ȳ = 18` satisfies
  `B B* = 18 I`), `block33_mul_star` (`3 [[1, 1], [1, -1]]`), `blockDiagonal_mul_star` (block
  diagonal matrices of such blocks), and the explicit elements: `p19_norm` (`x = 1`, `y = 3 + ω`,
  `ω² - ω + 5 = 0`, `y ȳ = 17`), `p7_norm` (`α = 1 + ζ + ζ² + ζ⁴`, `α ᾱ = 2`, `(3α)(3ᾱ) = 18`,
  `α² - α + 2 = 0`), `p5_norm` and `p5_unit` (`x x̄ + y ȳ = 18` and `x · x(ζ²) x(ζ³) x(ζ⁴) = 11`,
  so `x` is a unit at `3`).
  Not formalised: that the blocks have the stated `3`-adic elementary divisors.
-/

open Matrix

namespace Plane18.Order19.Char

/-- `3` is a primitive root modulo `5`, `7` and `19`. -/
theorem three_primitive_root :
    orderOf (3 : ZMod 5) = 4 ∧ orderOf (3 : ZMod 7) = 6 ∧ orderOf (3 : ZMod 19) = 18 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, by decide⟩

section Rank

variable {k : Type*} [Field k] {m : Type*} [Fintype m] [DecidableEq m]

theorem isUnit_det_map {R : Type*} [CommRing R] (κ : R →+* k) {U : Matrix m m R}
    (hU : IsUnit U.det) : IsUnit (U.map κ).det := by
  have := RingHom.map_det κ U
  rw [RingHom.mapMatrix_apply] at this
  rw [← this]; exact hU.map κ

/-- The rank does not change under a field automorphism applied to the entries. -/
theorem rank_map_ringEquiv (τ : k ≃+* k) (A : Matrix m m k) :
    (A.map τ).rank = A.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form A
  have hVd : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hUd : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  set N := (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) k) 0 0
    (0 : Matrix (Fin (Fintype.card m - A.rank)) (Fin (Fintype.card m - A.rank)) k)).submatrix e e
  have hN : N.map τ = N := by
    ext i j
    simp only [N, map_apply, submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;> simp [fromBlocks]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  have h' : V.map τ * A.map τ * U.map τ = N := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h, hN]
  have hrN : N.rank = A.rank := by
    rw [← h, rank_mul_eq_left_of_isUnit_det _ _ hUd, rank_mul_eq_right_of_isUnit_det _ _ hVd]
  have hU' : IsUnit (U.map τ).det := isUnit_det_map (τ : k →+* k) hUd
  have hV' : IsUnit (V.map τ).det := isUnit_det_map (τ : k →+* k) hVd
  rw [← hrN, ← h', rank_mul_eq_left_of_isUnit_det _ _ hU', rank_mul_eq_right_of_isUnit_det _ _ hV']

end Rank

section Smith

variable {R : Type*} [CommRing R] [IsDomain R] {k : Type*} [Field k] (κ : R →+* k)
  {m : Type*} [Fintype m] [DecidableEq m]

/-- `9 X⁻¹` for `X = U diag(3^(e_i)) V`: all `e_i ≤ 2` and `V Y U = diag(3^(2-e_i))`. -/
theorem smith_inverse (h3 : κ 3 = 0) (h30 : (3 : R) ≠ 0) (U V Y : Matrix m m R)
    (hU : IsUnit U.det) (e : m → ℕ)
    (hXY : U * diagonal (fun i => (3 : R) ^ e i) * V * Y = (9 : R) • (1 : Matrix m m R)) :
    (∀ i, e i ≤ 2) ∧ V * Y * U = diagonal (fun i => (3 : R) ^ (2 - e i)) := by
  set Z := V * Y * U
  have hD : diagonal (fun i => (3 : R) ^ e i) * Z = (9 : R) • (1 : Matrix m m R) := by
    have h1 : U⁻¹ * (U * diagonal (fun i => (3 : R) ^ e i) * V * Y) * U =
        U⁻¹ * ((9 : R) • (1 : Matrix m m R)) * U := by rw [hXY]
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      nonsing_inv_mul _ hU] at h1
    rw [← Matrix.mul_assoc U⁻¹ U, nonsing_inv_mul _ hU, Matrix.one_mul] at h1
    simpa [Z, Matrix.mul_assoc] using h1
  have hent : ∀ i j, (3 : R) ^ e i * Z i j = 9 * (1 : Matrix m m R) i j := by
    intro i j
    have := congrFun (congrFun hD i) j
    simpa [diagonal_mul] using this
  have hle : ∀ i, e i ≤ 2 := by
    intro i
    by_contra hlt
    push Not at hlt
    have h := hent i i
    rw [one_apply_eq, mul_one] at h
    obtain ⟨d, hd⟩ : ∃ d, e i = d + 3 := ⟨e i - 3, by omega⟩
    rw [hd] at h
    have : (9 : R) * ((3 : R) * ((3 : R) ^ d * Z i i)) = 9 * 1 := by
      rw [mul_one]; nth_rewrite 2 [← h]; ring
    have h9 : (9 : R) ≠ 0 := by
      rw [show (9 : R) = 3 ^ 2 by norm_num]; exact pow_ne_zero _ h30
    have hu := mul_left_cancel₀ h9 this
    have := congrArg κ hu
    rw [map_mul, h3, zero_mul, map_one] at this
    exact zero_ne_one this
  refine ⟨hle, ?_⟩
  ext i j
  have h := hent i j
  by_cases hij : i = j
  · subst hij
    rw [one_apply_eq, mul_one] at h
    rw [diagonal_apply_eq]
    have h' : (3 : R) ^ e i * Z i i = 3 ^ e i * 3 ^ (2 - e i) := by
        rw [h, ← pow_add, show e i + (2 - e i) = 2 from by have := hle i; omega]; norm_num
    exact mul_left_cancel₀ (pow_ne_zero _ h30) h'
  · rw [one_apply_ne hij, mul_zero] at h
    rw [diagonal_apply_ne _ hij]
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ h30)

omit [IsDomain R] in
/-- The rank of `κ(diag(3^(e_i)))` is `#{i : e_i = 0}`. -/
theorem rank_diag (h3 : κ 3 = 0) (e : m → ℕ) :
    ((diagonal fun i => (3 : R) ^ e i).map κ).rank = Fintype.card {i // e i = 0} := by
  classical
  rw [diagonal_map (map_zero κ), rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [h3])

/-- **Proposition `prop:char` (a)**, given a Smith form `X = U diag(3^(e_i)) V` over `R`:
`X X* = 18 I` forces `e_i ≤ 2` and `#{e_i = 0} = #{e_i = 2}` (elementary divisors
`1^a 3^(m-2a) 9^a`). -/
theorem char_a (c : R →+* R) (τ : k ≃+* k) (hcτ : ∀ r, κ (c r) = τ (κ r))
    (h2 : IsUnit (2 : R)) (h3 : κ 3 = 0) (h30 : (3 : R) ≠ 0)
    (X U V : Matrix m m R) (hU : IsUnit U.det) (hV : IsUnit V.det) (e : m → ℕ)
    (hX : X = U * diagonal (fun i => (3 : R) ^ e i) * V)
    (hXX : X * (X.map c)ᵀ = (18 : R) • (1 : Matrix m m R)) :
    (∀ i, e i ≤ 2) ∧ Fintype.card {i // e i = 0} = Fintype.card {i // e i = 2} := by
  set u : R := ↑h2.unit⁻¹
  have hu2 : u * 2 = 1 := by simp [u]
  set Y := u • (X.map c)ᵀ
  have hXY : X * Y = (9 : R) • (1 : Matrix m m R) := by
    rw [Matrix.mul_smul, hXX, smul_smul]
    congr 1
    rw [show (18 : R) = 2 * 9 by norm_num, ← mul_assoc, hu2, one_mul]
  have hXY' := hXY
  rw [hX] at hXY'
  obtain ⟨hle, hZ⟩ := smith_inverse κ h3 h30 U V Y hU e hXY'
  refine ⟨hle, ?_⟩
  -- rank of `κ X`
  have hrX : (X.map κ).rank = Fintype.card {i // e i = 0} := by
    rw [hX, Matrix.map_mul, Matrix.map_mul,
      rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map κ hV),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map κ hU), rank_diag κ h3]
  -- rank of `κ Y`
  have hrY : (Y.map κ).rank = Fintype.card {i // e i = 2} := by
    have hmap : V.map κ * Y.map κ * U.map κ = (diagonal fun i => (3 : R) ^ (2 - e i)).map κ := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hZ]
    calc (Y.map κ).rank = (V.map κ * Y.map κ * U.map κ).rank := by
          rw [rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map κ hU),
            rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map κ hV)]
      _ = Fintype.card {i // 2 - e i = 0} := by rw [hmap, rank_diag κ h3]
      _ = _ := ?_
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by have := hle i; omega)
  -- `κ Y = κ(u) • (τ(κ X))ᵀ`
  have hYX : Y.map κ = κ u • ((X.map κ).map τ)ᵀ := by
    ext i j
    simp [Y, hcτ]
  have hku : κ u ≠ 0 := (h2.unit⁻¹.isUnit.map κ).ne_zero
  rw [← hrX, ← hrY, hYX, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hku),
    rank_transpose, rank_map_ringEquiv]

end Smith

section Blocks

variable {R : Type*} [CommRing R] (c : R →+* R)

/-- `B* = (B.map c)ᵀ` for the conjugation `c`. -/
def star' {m n : Type*} (B : Matrix m n R) : Matrix n m R := (B.map c)ᵀ

/-- A block `[[x, y], [-ȳ, x̄]]` with `x x̄ + y ȳ = 18` (`c` an involution). -/
theorem block_mul_star (hc : ∀ r, c (c r) = r) (x y : R) (h : x * c x + y * c y = 18) :
    !![x, y; -c y, c x] * star' c !![x, y; -c y, c x] = (18 : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [star', Matrix.mul_apply, Fin.sum_univ_two, hc, map_neg] <;>
    first | linear_combination h | ring

/-- The block `3 [[1, 1], [1, -1]]`. -/
theorem block33_mul_star :
    !![(3 : R), 3; 3, -3] * star' c !![(3 : R), 3; 3, -3] =
      (18 : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star', Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

/-- Block diagonal matrices of blocks with `B B* = 18 I` satisfy `X X* = 18 I`. -/
theorem blockDiagonal_mul_star {o n : Type*} [Fintype o] [DecidableEq o] [Fintype n]
    [DecidableEq n] (B : o → Matrix n n R)
    (hB : ∀ i, B i * star' c (B i) = (18 : R) • (1 : Matrix n n R)) :
    blockDiagonal B * star' c (blockDiagonal B) = (18 : R) • (1 : Matrix (n × o) (n × o) R) := by
  have : star' c (blockDiagonal B) = blockDiagonal fun i => star' c (B i) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [star', transpose_apply, map_apply, blockDiagonal_apply]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact map_zero c
  rw [this, ← blockDiagonal_mul]
  simp_rw [hB]
  rw [show (fun _ : o => (18 : R) • (1 : Matrix n n R)) = (18 : R) • (1 : o → Matrix n n R)
    from rfl, blockDiagonal_smul]
  congr 1
  exact blockDiagonal_one

/-- `p = 19`: `ω = (1 + √-19)/2`, `ω² - ω + 5 = 0`, `ω̄ = 1 - ω`; `y = 3 + ω` has `y ȳ = 17`, so
`x = 1`, `y` give `x x̄ + y ȳ = 18`. -/
theorem p19_norm (ω : R) (hω : ω ^ 2 - ω + 5 = 0) :
    (3 + ω) * (3 + (1 - ω)) = 17 ∧ 1 * 1 + (3 + ω) * (3 + (1 - ω)) = 18 := by
  constructor <;> linear_combination (-1 : R) * hω

/-- `p = 7`: `α = 1 + ζ + ζ² + ζ⁴`, `ᾱ = 1 + ζ⁶ + ζ⁵ + ζ³`: `α ᾱ = 2`, `α² - α + 2 = 0`, and
`(3α)(3ᾱ) = 18`, `4 · 4 + α ᾱ = 18`. -/
theorem p7_norm (ζ : R) (hζ : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    (1 + ζ + ζ ^ 2 + ζ ^ 4) * (1 + ζ ^ 6 + ζ ^ 5 + ζ ^ 3) = 2 ∧
    (1 + ζ + ζ ^ 2 + ζ ^ 4) ^ 2 - (1 + ζ + ζ ^ 2 + ζ ^ 4) + 2 = 0 ∧
    (3 * (1 + ζ + ζ ^ 2 + ζ ^ 4)) * (3 * (1 + ζ ^ 6 + ζ ^ 5 + ζ ^ 3)) = 18 ∧
    4 * 4 + (1 + ζ + ζ ^ 2 + ζ ^ 4) * (1 + ζ ^ 6 + ζ ^ 5 + ζ ^ 3) = 18 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (ζ ^ 4 + 2 * ζ - 1) * hζ
  · linear_combination (ζ ^ 2 - ζ + 2) * hζ
  · linear_combination (9 : R) * (ζ ^ 4 + 2 * ζ - 1) * hζ
  · linear_combination (ζ ^ 4 + 2 * ζ - 1) * hζ

/-- `p = 5`: `x = -2-2ζ-2ζ²-ζ³`, `y = -2-2ζ+2ζ²-ζ³` (conjugation `ζ ↦ ζ⁴`): `x x̄ + y ȳ = 18`. -/
theorem p5_norm (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    (-2 - 2 * ζ - 2 * ζ ^ 2 - ζ ^ 3) * (-2 - 2 * ζ ^ 4 - 2 * ζ ^ 3 - ζ ^ 2) +
      (-2 - 2 * ζ + 2 * ζ ^ 2 - ζ ^ 3) * (-2 - 2 * ζ ^ 4 + 2 * ζ ^ 3 - ζ ^ 2) = 18 := by
  linear_combination (4 * ζ ^ 3 - 4 * ζ ^ 2 + 18 * ζ - 10) * hζ

/-- `p = 5`: the norm of `x` is `x · x(ζ²) · x(ζ³) · x(ζ⁴) = 11`, prime to `3`; so `x` is a unit
in `ℤ₃[ζ₅]`. -/
theorem p5_unit (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    (-2 - 2 * ζ - 2 * ζ ^ 2 - ζ ^ 3) *
      ((-2 - 2 * ζ ^ 2 - 2 * ζ ^ 4 - ζ ^ 6) * (-2 - 2 * ζ ^ 3 - 2 * ζ ^ 6 - ζ ^ 9) *
        (-2 - 2 * ζ ^ 4 - 2 * ζ ^ 8 - ζ ^ 12)) = 11 := by
  linear_combination (ζ ^ 26 + ζ ^ 25 + 2 * ζ ^ 24 + 4 * ζ ^ 23 + 4 * ζ ^ 22 + 9 * ζ ^ 21 +
    9 * ζ ^ 20 + 14 * ζ ^ 19 + 14 * ζ ^ 18 + 20 * ζ ^ 17 + 23 * ζ ^ 16 + 25 * ζ ^ 15 +
    28 * ζ ^ 14 + 28 * ζ ^ 13 + 32 * ζ ^ 12 + 35 * ζ ^ 11 + 33 * ζ ^ 10 + 28 * ζ ^ 9 +
    32 * ζ ^ 8 + 24 * ζ ^ 7 + 35 * ζ ^ 6 + 13 * ζ ^ 5 + 24 * ζ ^ 4 + 8 * ζ ^ 3 + 16 * ζ ^ 2 +
    11 * ζ + 5) * hζ

end Blocks

end Plane18.Order19.Char
