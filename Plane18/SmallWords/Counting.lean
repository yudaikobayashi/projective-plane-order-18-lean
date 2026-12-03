import Plane18.Plane

/-!
# Counting lemmas for a point set in a projective plane

For a point set `T` and a line `ℓ`, `pl.meet T ℓ` is `|ℓ ∩ T|`.  We prove the three standard
double counts:

* pencil: `∑_{ℓ ∋ x} |ℓ ∩ T| = |T| + n·[x ∈ T]`;
* incidences: `∑_ℓ |ℓ ∩ T| = (n + 1) |T|`;
* pairs: `∑_ℓ |ℓ ∩ T|² = |T| (n + |T|)`.
-/

open Finset
open scoped Classical

namespace Plane18

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n)

/-- `|ℓ ∩ T|`. -/
noncomputable def meet (T : Finset P) (ℓ : L) : ℕ := (T.filter fun x => pl.inc x ℓ).card

lemma meet_eq_sum (T : Finset P) (ℓ : L) :
    pl.meet T ℓ = ∑ y ∈ T, if pl.inc y ℓ then 1 else 0 := by
  rw [meet, Finset.card_filter]

/-- Pencil count. -/
theorem sum_meet_pencil (T : Finset P) (x : P) :
    ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ), pl.meet T ℓ
      = T.card + if x ∈ T then n else 0 := by
  simp_rw [pl.meet_eq_sum]
  rw [Finset.sum_comm]
  have h : ∀ y ∈ T, (∑ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ), if pl.inc y ℓ then 1 else 0)
      = if x = y then n + 1 else 1 := by
    intro y _
    rw [← pl.card_lines_through x y, ← Finset.card_filter, Finset.filter_filter]
  rw [Finset.sum_congr rfl h]
  by_cases hx : x ∈ T
  · rw [← Finset.add_sum_erase T _ hx]
    have : ∀ y ∈ T.erase x, (if x = y then n + 1 else 1) = 1 := by
      intro y hy
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hy))]
    rw [Finset.sum_congr rfl this, if_pos rfl, if_pos hx]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  · have : ∀ y ∈ T, (if x = y then n + 1 else 1) = 1 := by
      intro y hy
      rw [if_neg]; rintro rfl; exact hx hy
    rw [Finset.sum_congr rfl this, if_neg hx]
    simp

/-- Incidence count. -/
theorem sum_meet (T : Finset P) : ∑ ℓ, pl.meet T ℓ = (n + 1) * T.card := by
  simp_rw [pl.meet_eq_sum]
  rw [Finset.sum_comm]
  have h : ∀ y ∈ T, (∑ ℓ : L, if pl.inc y ℓ then 1 else 0) = n + 1 := by
    intro y _
    rw [← Finset.card_filter]; exact pl.card_through y
  rw [Finset.sum_congr rfl h]
  simp [mul_comm]

/-- Pair count. -/
theorem sum_meet_sq (T : Finset P) :
    ∑ ℓ, pl.meet T ℓ ^ 2 = T.card * (n + T.card) := by
  have h1 : ∀ ℓ : L, pl.meet T ℓ ^ 2
      = ∑ y ∈ T, ∑ z ∈ T, if pl.inc y ℓ ∧ pl.inc z ℓ then 1 else 0 := by
    intro ℓ
    rw [sq, pl.meet_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases a : pl.inc y ℓ <;> by_cases b : pl.inc z ℓ <;> simp [a, b]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset L)) (t := T)]
  have h2 : ∀ y ∈ T, ∀ z ∈ T,
      (∑ ℓ : L, if pl.inc y ℓ ∧ pl.inc z ℓ then 1 else 0) = if y = z then n + 1 else 1 := by
    intro y _ z _
    rw [← Finset.card_filter]; exact pl.card_lines_through y z
  rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => h2 y hy z hz]
  have h3 : ∀ y ∈ T, (∑ z ∈ T, if y = z then n + 1 else 1) = n + T.card := by
    intro y hy
    rw [← Finset.add_sum_erase T _ hy, if_pos rfl]
    have : ∀ z ∈ T.erase y, (if y = z then n + 1 else 1) = 1 := by
      intro z hz
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hz))]
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hy]
    have := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  rw [Finset.sum_congr rfl h3]
  simp

end ProjectivePlane

end Plane18
