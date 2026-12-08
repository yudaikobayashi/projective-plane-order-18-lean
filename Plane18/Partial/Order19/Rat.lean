import Mathlib

/-!
# Rational conditions (paper, Proposition `prop:rat`), algebraic cores

`σ` of prime order `p` with `f` fixed points and `m` orbits of length `p`, `v = f + m p`,
`t = f + m`, `D = diag(1^f, p^m)`, `w = (1^f, p^m)ᵀ`. The proposition says that a rational
`σ`-equivariant `N` with `N Nᵀ = n I + J` exists iff (e0) `D ≅ n D + w wᵀ` over `ℚ` and (e1) the
Hermitian forms `I_m`, `n I_m` over `ℚ(ζ_p)/ℚ(ζ_p)^+` are equivalent.

Formalised (the classification theorems used in the paper — Hasse–Minkowski, Witt cancellation,
Landherr's theorem, the Hasse norm theorem — are not):
* `dot_ind`, `ind_gram`: the Gram matrices of the orbit indicators under `I` and `n I + J` are
  `D` and `n D + w wᵀ`; `dot_J_eq_zero`: `J` vanishes on vectors with coordinate sum `0` (so on
  the complement `V'` the forms are `I` and `n I`).
* `e0_split`: for `y ∈ U = ker wᵀ`, `eᵀ D y = 0 = eᵀ (n D + w wᵀ) y`, `eᵀ D e = v`,
  `eᵀ (n D + w wᵀ) e = v (n + v)`, and on `U` the second form is `n` times the first;
  `n_add_v`: `n + v = (n + 1)²` when `v = n² + n + 1`.
* `isSquare_of_scaled_isometry`: if `Pᵀ A P = c A` with `det A ≠ 0` in odd dimension, `c` is a
  square (the discriminant step for `r = t - 1` odd).
* `n18`: the numerical facts for `n = 18`: `v = 343 = f + m p` for `(p, f, m) = (5, 13, 66),
  (7, 0, 49), (19, 1, 18)`; `(-1)^((t-1)/2) p^m v = -7 · □` for `p = 5, 19` and `p^m v = □` for
  `p = 7`; the form `⟨1, -2, 7⟩` is isotropic over `ℚ` (`1 - 2·2² + 7 = 0`), hence
  `(2, -7)_q = 1` for every `q`; `2` has order `3` mod `7`, so `-1 ∉ ⟨2⟩`; `v_3(18) = 2`
  (`9 ∣ 18`, `27 ∤ 18`).
  (`18 = N(3α)` with `α = 1 + ζ₇ + ζ₇² + ζ₇⁴` is `Char.p7_norm`.)
-/

open Matrix Finset

namespace Plane18.Order19.Rat

section Orbits

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq Ω] (o : V → Ω)
  {R : Type*} [CommRing R]

/-- The indicator vector of the orbit `ω`. -/
def ind (ω : Ω) : V → R := fun x => if o x = ω then 1 else 0

omit [DecidableEq V] in
/-- `1_O · 1_O' = |O| [O = O']`. -/
theorem dot_ind (ω ω' : Ω) :
    ind (R := R) o ω ⬝ᵥ ind o ω' =
      if ω = ω' then ((univ.filter fun x => o x = ω).card : R) else 0 := by
  simp only [dotProduct, ind, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · subst h
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp [Finset.filter_filter]
  · refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.symm.trans h1) h

omit [DecidableEq V] [DecidableEq Ω] in
/-- `J` vanishes on vectors with coordinate sum `0`. -/
theorem dot_J_eq_zero (x y : V → R) (hy : ∑ i, y i = 0) :
    x ⬝ᵥ ((of fun _ _ => (1 : R) : Matrix V V R) *ᵥ y) = 0 := by
  have : (of fun _ _ => (1 : R) : Matrix V V R) *ᵥ y = 0 := by
    ext i; simp [mulVec, dotProduct, hy]
  rw [this, dotProduct_zero]

/-- `1_Oᵀ (n I + J) 1_O' = n |O| [O = O'] + |O| |O'|`. -/
theorem ind_gram (n : R) (ω ω' : Ω) :
    ind (R := R) o ω ⬝ᵥ ((n • (1 : Matrix V V R) + of fun _ _ => (1 : R)) *ᵥ ind o ω') =
      n * (if ω = ω' then ((univ.filter fun x => o x = ω).card : R) else 0) +
        ((univ.filter fun x => o x = ω).card : R) * ((univ.filter fun x => o x = ω').card : R) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, dot_ind, smul_eq_mul]
  congr 1
  have h1 : (of fun _ _ => (1 : R) : Matrix V V R) *ᵥ ind o ω' =
      fun _ => ((univ.filter fun x => o x = ω').card : R) := by
    ext i; simp [mulVec, dotProduct, ind, Finset.sum_boole]
  rw [h1]
  simp [dotProduct, ind, Finset.sum_ite]

end Orbits

section E0

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (d : ι → R) (n : R)

/-- `G = n D + w wᵀ` with `D = diag d`, `w = d`. -/
def G : Matrix ι ι R := n • diagonal d + vecMulVec d d

/-- **(e0), splitting off `e`**: for `y ∈ U = ker wᵀ` and `z ∈ U`. -/
theorem e0_split (y z : ι → R) (hy : d ⬝ᵥ y = 0) (hz : d ⬝ᵥ z = 0) :
    (fun _ => (1 : R)) ⬝ᵥ (diagonal d *ᵥ y) = 0 ∧
    (fun _ => (1 : R)) ⬝ᵥ (G d n *ᵥ y) = 0 ∧
    (fun _ => (1 : R)) ⬝ᵥ (diagonal d *ᵥ fun _ => 1) = ∑ i, d i ∧
    (fun _ => (1 : R)) ⬝ᵥ (G d n *ᵥ fun _ => 1) = (∑ i, d i) * (n + ∑ i, d i) ∧
    y ⬝ᵥ (G d n *ᵥ z) = n * (y ⬝ᵥ (diagonal d *ᵥ z)) := by
  have hDy : ∀ u : ι → R, (fun _ => (1 : R)) ⬝ᵥ (diagonal d *ᵥ u) = d ⬝ᵥ u := by
    intro u; simp [mulVec_diagonal, dotProduct]
  have hG : ∀ u : ι → R, G d n *ᵥ u = n • (diagonal d *ᵥ u) + (d ⬝ᵥ u) • d := by
    intro u
    rw [G, add_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i; simp [mul_comm]
  have h1 : d ⬝ᵥ (fun _ => (1 : R)) = ∑ i, d i := by simp [dotProduct]
  have h1' : (fun _ => (1 : R)) ⬝ᵥ d = ∑ i, d i := by simp [dotProduct]
  refine ⟨by rw [hDy, hy], ?_, by rw [hDy, h1], ?_, ?_⟩
  · rw [hG, dotProduct_add, dotProduct_smul, hDy, hy, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [hG, dotProduct_add, dotProduct_smul, hDy, h1, dotProduct_smul, h1', smul_eq_mul,
      smul_eq_mul]
    ring
  · rw [hG, dotProduct_add, dotProduct_smul, hz, zero_smul, dotProduct_zero, add_zero,
      smul_eq_mul]

/-- `n + v = (n + 1)²` for `v = n² + n + 1`. -/
theorem n_add_v (n : R) : n + (n ^ 2 + n + 1) = (n + 1) ^ 2 := by ring

end E0

section Disc

variable {K : Type*} [Field K] {r : ℕ}

/-- **Discriminant step**: if `Pᵀ A P = c A`, `det A ≠ 0` and the dimension `r` is odd, then `c`
is a square. -/
theorem isSquare_of_scaled_isometry (hr : Odd r) (A P : Matrix (Fin r) (Fin r) K) (c : K)
    (hA : A.det ≠ 0) (h : Pᵀ * A * P = c • A) : IsSquare c := by
  have hdet := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, det_smul, Fintype.card_fin] at hdet
  have hc : c ^ r = P.det ^ 2 := by
    have : (c ^ r - P.det ^ 2) * A.det = 0 := by rw [sub_mul, ← hdet]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hA)
  obtain ⟨s, rfl⟩ := hr
  by_cases hc0 : c = 0
  · exact ⟨0, by rw [hc0, mul_zero]⟩
  · refine ⟨P.det / c ^ s, ?_⟩
    rw [div_mul_div_comm, ← pow_two, ← hc, eq_div_iff (mul_ne_zero (pow_ne_zero _ hc0)
      (pow_ne_zero _ hc0))]
    ring

end Disc

/-- Numerical facts for `n = 18` used in Proposition `prop:rat`. -/
theorem n18 :
    -- `v = 343 = 18² + 18 + 1 = f + m p`
    (343 = 18 ^ 2 + 18 + 1 ∧ 343 = 13 + 66 * 5 ∧ 343 = 0 + 49 * 7 ∧ 343 = 1 + 18 * 19) ∧
    -- `t = f + m` odd for `p = 5, 19`, `(t - 1)/2` odd, and `(-1)^((t-1)/2) p^m v = -7 · □`
    ((79 - 1) / 2 = 39 ∧ (19 - 1) / 2 = 9 ∧
      (-1 : ℤ) ^ 39 * 5 ^ 66 * 343 = -7 * (5 ^ 33 * 7) ^ 2 ∧
      (-1 : ℤ) ^ 9 * 19 ^ 18 * 343 = -7 * (19 ^ 9 * 7) ^ 2) ∧
    -- `p = 7`: `p^m v = 7^52` is a square
    ((7 : ℤ) ^ 49 * 343 = (7 ^ 26) ^ 2) ∧
    -- `⟨1, -2, 7⟩` is isotropic over `ℚ`, so `(2, -7)_q = 1` for all `q`
    ((1 : ℚ) ^ 2 - 2 * 2 ^ 2 + 7 * 1 ^ 2 = 0) ∧
    -- `2` has order `3` modulo `7`, so `-1` is not a power of `2` modulo `7`
    (orderOf (2 : ZMod 7) = 3 ∧ ∀ k : ℕ, (2 : ZMod 7) ^ k ≠ -1) ∧
    -- `v_3(18) = 2`
    (3 ^ 2 ∣ 18 ∧ ¬ 3 ^ 3 ∣ 18) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨?_, ?_⟩, ?_⟩
  · rw [orderOf_eq_iff (by norm_num)]; exact ⟨by decide, by decide⟩
  · intro k
    have h3 : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [← Nat.mod_add_div k 3, pow_add, pow_mul, h3, one_pow, mul_one]
    have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases (k % 3) <;> decide
  · decide

end Plane18.Order19.Rat
