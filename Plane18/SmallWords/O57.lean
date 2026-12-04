import Mathlib

/-!
# Hand parts of Proposition `o57` of `small-words.tex`

Proposition `o57`: for a plane `Π` of order `18`, no collineation of order `3` normalizes a
subgroup of order `19`; consequently a collineation `σ` of order `19` forces `Aut Π = ⟨σ⟩`.
The first statement rests on a computer search in the case `f = 7`; here we formalize only the
elementary arithmetic used around it.

* **Fixed rows** (`FixedRow`).  A fixed row of the quotient matrix `K` has entries `3 b_j` on the
  `f - 2` fixed columns and a constant entry `a_k` on each of the `(19 - f)/3` column cycles of
  length `3`; row sum `18` and square sum `36` give `∑ b + ∑ a = 6`, `3 ∑ b² + ∑ a² = 12`.
  - `FixedRow.normalize`: the two normalized equations;
  - `FixedRow.b_le_one`: every `b_j ∈ {0, 1}`;
  - `FixedRow.no_f19`: `f = 19` (no cycles) is impossible;
  - `FixedRow.no_f13`: `f = 13` (two cycles) is impossible;
  - `FixedRow.f7_types`: for `f = 7` the five possible types.
* **Group order** (last paragraph of the proof).
  - `orderOf_three_zmod19`: `3` has multiplicative order `18` mod `19`;
  - `eighteen_dvd_of_three_pow_mod19`: `3 ^ a ≡ 1 (mod 19) → 18 ∣ a`;
  - `card_mod19_of_unique_fixedPoint`: a group of order `19` acting with a single fixed point
    on a finite set gives size `≡ 1 (mod 19)`;
  - `three_pow_eq_one_of_le_81`: `3 ^ c ≡ 1 (mod 19)` and `3 ^ c ≤ 81` force `c = 0`.
* **Small congruences** used in the first paragraph: `cube_roots_one_zmod19`
  (`k³ = 1 ↔ k ∈ {1, 7, 11}`) and `affine_seven_unique_fixed` (`x ↦ 7x + c` has exactly one
  fixed point on `ℤ/19`).
* **Gram argument** (the `7:3` case `f = 13`, `agents/o21.md`, H4): `det (6I + J) = 6¹¹ · 18`
  for `12 × 12` matrices (`det_six_one_add_J`), and twelve vectors in `ℚ¹¹` cannot have Gram
  matrix `6I + J` (`no_gram_six_one_add_J`).

The computer parts (the `49` classes for `f = 7`) are not formalized.
-/

open Finset

namespace Plane18

namespace O57

/-! ## Fixed rows -/

section FixedRow

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Proposition `o57` (fixed rows): the raw row conditions `3 ∑ b + 3 ∑ a = 18` and
`9 ∑ b² + 3 ∑ a² = 36` (each cycle entry `a_k` occurs on three columns) normalize to
`∑ b + ∑ a = 6` and `3 ∑ b² + ∑ a² = 12`. -/
theorem FixedRow.normalize (b : ι → ℕ) (a : κ → ℕ)
    (hsum : ∑ j, 3 * b j + ∑ k, 3 * a k = 18)
    (hsq : ∑ j, (3 * b j) ^ 2 + ∑ k, 3 * a k ^ 2 = 36) :
    ∑ j, b j + ∑ k, a k = 6 ∧ 3 * ∑ j, b j ^ 2 + ∑ k, a k ^ 2 = 12 := by
  simp only [← Finset.mul_sum, mul_pow] at hsum hsq
  constructor <;> omega

private lemma sum_le_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s, f x ^ 2 :=
  Finset.sum_le_sum fun x _ => Nat.le_self_pow (by norm_num) _

/-- Proposition `o57` (fixed rows): if `∑ b + ∑ a = 6` and `3 ∑ b² + ∑ a² = 12`, then every
`b_j ≤ 1`.  (If `b_j ≥ 2` then `3 b_j² ≥ 12` forces all other entries to vanish, and the row sum
would be `2 ≠ 6`.) -/
theorem FixedRow.b_le_one [DecidableEq ι] (b : ι → ℕ) (a : κ → ℕ)
    (h1 : ∑ j, b j + ∑ k, a k = 6) (h2 : 3 * ∑ j, b j ^ 2 + ∑ k, a k ^ 2 = 12) (j : ι) :
    b j ≤ 1 := by
  by_contra hj
  push Not at hj
  have e1 := Finset.add_sum_erase univ b (mem_univ j)
  have e2 := Finset.add_sum_erase univ (fun i => b i ^ 2) (mem_univ j)
  have r1 := sum_le_sum_sq (univ.erase j) b
  have r2 := sum_le_sum_sq univ a
  have hsq : 4 ≤ b j ^ 2 := by nlinarith
  have z1 := Nat.zero_le (∑ x ∈ univ.erase j, b x)
  have z2 := Nat.zero_le (∑ x ∈ univ.erase j, b x ^ 2)
  have z3 := Nat.zero_le (∑ x, a x)
  have z4 := Nat.zero_le (∑ x, a x ^ 2)
  have h6 : 6 ≤ b j := by linarith
  have h36 : 36 ≤ b j ^ 2 := by nlinarith
  linarith

/-- With all `b_j ∈ {0, 1}`, `∑ b² = ∑ b`. -/
private lemma sum_sq_of_le_one (b : ι → ℕ) (hb : ∀ j, b j ≤ 1) :
    ∑ j, b j ^ 2 = ∑ j, b j :=
  Finset.sum_congr rfl fun j _ => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb j) with h | h <;> simp [h]

/-- Proposition `o57` (fixed rows): with `u = ∑ b`, the equations become `u + ∑ a = 6` and
`3u + ∑ a² = 12`. -/
theorem FixedRow.reduced [DecidableEq ι] (b : ι → ℕ) (a : κ → ℕ)
    (h1 : ∑ j, b j + ∑ k, a k = 6) (h2 : 3 * ∑ j, b j ^ 2 + ∑ k, a k ^ 2 = 12) :
    (∀ j, b j ≤ 1) ∧ ∑ j, b j + ∑ k, a k = 6 ∧ 3 * ∑ j, b j + ∑ k, a k ^ 2 = 12 := by
  have hb := FixedRow.b_le_one b a h1 h2
  exact ⟨hb, h1, by rwa [← sum_sq_of_le_one b hb]⟩

/-- Proposition `o57`, case `f = 19`: a fixed row with `17` fixed columns and no cycles is
impossible (the two equations give `∑ b = 6` and `∑ b = 4`). -/
theorem FixedRow.no_f19 (b : Fin 17 → ℕ) (a : Fin 0 → ℕ)
    (hsum : ∑ j, 3 * b j + ∑ k, 3 * a k = 18)
    (hsq : ∑ j, (3 * b j) ^ 2 + ∑ k, 3 * a k ^ 2 = 36) : False := by
  obtain ⟨h1, h2⟩ := FixedRow.normalize b a hsum hsq
  obtain ⟨-, h1, h2⟩ := FixedRow.reduced b a h1 h2
  simp at h1 h2
  omega

/-- Proposition `o57`, case `f = 13`: a fixed row with `11` fixed columns and two cycles is
impossible (`s = a₁ + a₂` would satisfy `s² - 6s + 12 ≤ 0`). -/
theorem FixedRow.no_f13 (b : Fin 11 → ℕ) (a : Fin 2 → ℕ)
    (hsum : ∑ j, 3 * b j + ∑ k, 3 * a k = 18)
    (hsq : ∑ j, (3 * b j) ^ 2 + ∑ k, 3 * a k ^ 2 = 36) : False := by
  obtain ⟨h1, h2⟩ := FixedRow.normalize b a hsum hsq
  obtain ⟨-, h1, h2⟩ := FixedRow.reduced b a h1 h2
  simp only [Fin.sum_univ_two] at h1 h2
  nlinarith [sq_nonneg ((a 0 : ℤ) - a 1), sq_nonneg ((a 0 : ℤ) + a 1 - 3)]

/-- The five fixed-row types for `f = 7`, as `(u, {a₁, a₂, a₃, a₄})` with `u = ∑ b`. -/
def f7Types : List (ℕ × Multiset ℕ) :=
  [(0, {2, 2, 2, 0}), (0, {3, 1, 1, 1}), (1, {2, 2, 1, 0}), (2, {2, 1, 1, 0}), (3, {1, 1, 1, 0})]

/-- Proposition `o57`, case `f = 7`: a fixed row with `5` fixed columns and four cycles has all
`b_j ∈ {0, 1}`, and `(∑ b, {a₁, a₂, a₃, a₄})` is one of the five types `f7Types`:
`(0, {2,2,2,0})`, `(0, {3,1,1,1})`, `(1, {2,2,1,0})`, `(2, {2,1,1,0})`, `(3, {1,1,1,0})`. -/
theorem FixedRow.f7_types (b : Fin 5 → ℕ) (a : Fin 4 → ℕ)
    (hsum : ∑ j, 3 * b j + ∑ k, 3 * a k = 18)
    (hsq : ∑ j, (3 * b j) ^ 2 + ∑ k, 3 * a k ^ 2 = 36) :
    (∀ j, b j ≤ 1) ∧
      (∑ j, b j, ({a 0, a 1, a 2, a 3} : Multiset ℕ)) ∈ f7Types := by
  obtain ⟨h1, h2⟩ := FixedRow.normalize b a hsum hsq
  obtain ⟨hb, h1, h2⟩ := FixedRow.reduced b a h1 h2
  refine ⟨hb, ?_⟩
  simp only [Fin.sum_univ_four] at h1 h2
  generalize ∑ j, b j = u at h1 h2
  have ha0 : a 0 ≤ 3 := by nlinarith
  have ha1 : a 1 ≤ 3 := by nlinarith
  have ha2 : a 2 ≤ 3 := by nlinarith
  have ha3 : a 3 ≤ 3 := by nlinarith
  have hu : u = 6 - (a 0 + a 1 + a 2 + a 3) := by omega
  subst hu
  generalize a 0 = x0 at *
  generalize a 1 = x1 at *
  generalize a 2 = x2 at *
  generalize a 3 = x3 at *
  interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;>
    first | (norm_num at h2; done) | decide

end FixedRow

/-! ## Group order -/

/-- `3` has multiplicative order `18` modulo `19` (Proposition `o57`, last paragraph). -/
theorem orderOf_three_zmod19 : orderOf (3 : ZMod 19) = 18 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

/-- If `3 ^ a ≡ 1 (mod 19)` then `18 ∣ a` (Proposition `o57`, last paragraph). -/
theorem eighteen_dvd_of_three_pow_mod19 (a : ℕ) (h : 3 ^ a % 19 = 1) : 18 ∣ a := by
  rw [← orderOf_three_zmod19]
  apply orderOf_dvd_of_pow_eq_one
  have : ((3 ^ a : ℕ) : ZMod 19) = ((1 : ℕ) : ZMod 19) := by
    rw [ZMod.natCast_eq_natCast_iff']
    simpa using h
  simpa using this

/-- Proposition `o57`, last paragraph: `1 < 3 ^ c ≤ 81` is incompatible with
`3 ^ c ≡ 1 (mod 19)`; i.e. a `3`-group `M` with `|M| ≤ 81` and `|M| ≡ 1 (mod 19)` is trivial. -/
theorem three_pow_eq_one_of_le_81 (c : ℕ) (hle : 3 ^ c ≤ 81) (hmod : 3 ^ c % 19 = 1) :
    c = 0 := by
  obtain ⟨q, rfl⟩ := eighteen_dvd_of_three_pow_mod19 c hmod
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rfl
  · exfalso
    have : 3 ^ 18 ≤ 3 ^ (18 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Proposition `o57`, last paragraph: if a group of order `19` acts on a finite set with exactly
one fixed point (here: `⟨σ⟩` acting by conjugation on the `19`-complement `M`, fixing only `1`
since there is no element of order `57`), then the size of the set is `≡ 1 (mod 19)`. -/
theorem card_mod19_of_unique_fixedPoint {G α : Type*} [Group G] [Finite G] [MulAction G α]
    [Finite α] (hG : Nat.card G = 19) (hfix : Nat.card (MulAction.fixedPoints G α) = 1) :
    Nat.card α % 19 = 1 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hp : IsPGroup 19 G := IsPGroup.of_card (n := 1) (by simpa using hG)
  have := hp.card_modEq_card_fixedPoints α
  rw [hfix] at this
  exact this

/-- Proposition `o57`, last paragraph, combined: a group `M` of order `3 ^ c` with `|M| ≤ 81`, on
which a group of order `19` acts with `1` as its only fixed point, is trivial. -/
theorem complement_trivial {G M : Type*} [Group G] [Finite G] [MulAction G M] [Finite M]
    (c : ℕ) (hG : Nat.card G = 19) (hM : Nat.card M = 3 ^ c) (hle : Nat.card M ≤ 81)
    (hfix : Nat.card (MulAction.fixedPoints G M) = 1) : Nat.card M = 1 := by
  have h := card_mod19_of_unique_fixedPoint hG hfix
  rw [hM] at h hle ⊢
  rw [three_pow_eq_one_of_le_81 c hle h, pow_zero]

/-! ## Small congruences -/

/-- The cube roots of unity mod `19` are `1, 7, 11` (so `tσt⁻¹ = σ^k` with `k ∈ {1, 7, 11}`). -/
theorem cube_roots_one_zmod19 (k : ZMod 19) : k ^ 3 = 1 ↔ k = 1 ∨ k = 7 ∨ k = 11 := by
  revert k; decide

/-- `x ↦ 7x + c` has exactly one fixed point on `ℤ/19` (as `7 - 1` is invertible mod `19`). -/
theorem affine_seven_unique_fixed (c : ZMod 19) :
    (univ.filter fun x : ZMod 19 => 7 * x + c = x).card = 1 := by
  revert c; decide

/-! ## The Gram matrix `6I + J` (case `f = 13` of `7:3`) -/

/-- `6I + J` as a `12 × 12` rational matrix. -/
def gram12 : Matrix (Fin 12) (Fin 12) ℚ := Matrix.of fun i j => if i = j then 7 else 1

lemma gram12_eq : gram12 = (6 : ℚ) • (1 + Matrix.replicateCol Unit (fun _ : Fin 12 => (1 / 6 : ℚ)) *
    Matrix.replicateRow Unit (fun _ : Fin 12 => (1 : ℚ))) := by
  ext i j
  simp only [gram12, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
  split_ifs <;> norm_num

/-- `det (6I + J) = 6¹¹ · 18` for `12 × 12` matrices (`agents/o21.md`, H4: the Gram matrix
`6I + J` is nonsingular). -/
theorem det_six_one_add_J : gram12.det = 6 ^ 11 * 18 := by
  rw [gram12_eq, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  norm_num

/-- `agents/o21.md`, H4 (the `7:3` case `f = 13` of flag type): there are no twelve vectors in
`ℚ¹¹` with norms `7` and pairwise inner products `1`, since their Gram matrix `6I + J` would be
nonsingular of rank `12`, while a Gram matrix of vectors in an `11`-dimensional space has rank
at most `11`. -/
theorem no_gram_six_one_add_J (w : Fin 12 → Fin 11 → ℚ)
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 7 else 1) : False := by
  let W : Matrix (Fin 12) (Fin 11) ℚ := Matrix.of w
  have hG : W * W.transpose = gram12 := by
    ext i j
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, gram12]
    rw [← hw i j]
    rfl
  have hdet : IsUnit gram12.det := by
    rw [det_six_one_add_J]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hrank : gram12.rank = 12 := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet), Fintype.card_fin]
  have h1 := Matrix.rank_mul_le_left W W.transpose
  have h2 := Matrix.rank_le_width W
  rw [hG, hrank] at h1
  omega

end O57

end Plane18
