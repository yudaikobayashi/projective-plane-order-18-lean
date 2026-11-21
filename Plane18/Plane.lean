import Mathlib

/-!
# Finite projective planes

A finite projective plane of order `n`: points `P`, lines `L`, an incidence relation, such that two
distinct points lie on exactly one line, two distinct lines meet in exactly one point, every line
has `n + 1` points, every point lies on `n + 1` lines, and there are `n² + n + 1` points.
(The last three are consequences of the first two and one line with `n + 1` points; they are
included as axioms to keep the definition short.)
-/

open Finset Matrix
open scoped Classical

namespace Plane18

structure ProjectivePlane (P L : Type*) [Fintype P] [Fintype L] (n : ℕ) where
  inc : P → L → Prop
  line_through : ∀ x y : P, x ≠ y → ∃! ℓ : L, inc x ℓ ∧ inc y ℓ
  point_on : ∀ ℓ m : L, ℓ ≠ m → ∃! x : P, inc x ℓ ∧ inc x m
  card_on_line : ∀ ℓ : L, (univ.filter fun x => inc x ℓ).card = n + 1
  card_through : ∀ x : P, (univ.filter fun ℓ => inc x ℓ).card = n + 1
  card_points : Fintype.card P = n ^ 2 + n + 1
  card_lines : Fintype.card L = n ^ 2 + n + 1

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n)

/-- The incidence matrix. -/
noncomputable def N : Matrix P L ℤ := fun x ℓ => if pl.inc x ℓ then 1 else 0

/-- The number of lines through two points. -/
lemma card_lines_through (x y : P) :
    (univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc y ℓ).card = if x = y then n + 1 else 1 := by
  by_cases h : x = y
  · subst h; simpa using pl.card_through x
  · rw [ite_cond_eq_false _ _ (eq_false h), Finset.card_eq_one]
    obtain ⟨ℓ, hℓ, huniq⟩ := pl.line_through x y h
    exact ⟨ℓ, by ext m; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact
      ⟨fun hm => huniq m hm, fun hm => hm ▸ hℓ⟩⟩

/-- The number of points on two lines. -/
lemma card_points_on (ℓ m : L) :
    (univ.filter fun x => pl.inc x ℓ ∧ pl.inc x m).card = if ℓ = m then n + 1 else 1 := by
  by_cases h : ℓ = m
  · subst h; simpa using pl.card_on_line ℓ
  · rw [ite_cond_eq_false _ _ (eq_false h), Finset.card_eq_one]
    obtain ⟨x, hx, huniq⟩ := pl.point_on ℓ m h
    exact ⟨x, by ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact
      ⟨fun hy => huniq y hy, fun hy => hy ▸ hx⟩⟩

/-- `N Nᵀ = n I + J`. -/
theorem N_mul_transpose : pl.N * pl.Nᵀ = (n : ℤ) • (1 : Matrix P P ℤ) + Matrix.of fun _ _ => 1 := by
  ext x y
  have h := pl.card_lines_through x y
  simp only [Matrix.mul_apply, N, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply]
  have : ∑ ℓ : L, (if pl.inc x ℓ then (1 : ℤ) else 0) * (if pl.inc y ℓ then 1 else 0)
      = ((univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc y ℓ).card : ℤ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases a : pl.inc x ℓ <;> by_cases b : pl.inc y ℓ <;> simp [a, b]
  rw [this, h]
  by_cases hxy : x = y <;> simp [hxy]

end ProjectivePlane

end Plane18
