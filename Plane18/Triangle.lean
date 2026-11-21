import Plane18.FixedStructure

/-!
# Triangle structure

For a collineation `σ` of order `17` of a plane of order `18`, the three fixed points form a
triangle, the fixed lines are exactly its three sides, and each side carries exactly two fixed
points (paper, Section "The triangle case").
-/

open Finset Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L]

/-- The triangle structure of the fixed points and fixed lines. -/
theorem triangle_structure (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσP : σ.toP ^ 17 = 1) (hσL : σ.toL ^ 17 = 1) (hne : σ.toP ≠ 1) :
    ∃ (P0 P1 P2 : P) (L0 L1 L2 : L),
      σ.fixedPts = {P0, P1, P2} ∧ P0 ≠ P1 ∧ P0 ≠ P2 ∧ P1 ≠ P2 ∧
      ¬ Collinear3 pl P0 P1 P2 ∧
      pl.inc P1 L0 ∧ pl.inc P2 L0 ∧ ¬ pl.inc P0 L0 ∧
      pl.inc P0 L1 ∧ pl.inc P2 L1 ∧ ¬ pl.inc P1 L1 ∧
      pl.inc P0 L2 ∧ pl.inc P1 L2 ∧ ¬ pl.inc P2 L2 ∧
      σ.fixedLines = {L0, L1, L2} ∧
      L0 ≠ L1 ∧ L0 ≠ L2 ∧ L1 ≠ L2 := by
  have h3 := fixedPts_card_eq_three pl σ hσP hσL hne
  obtain ⟨P0, P1, P2, h01, h02, h12, hF⟩ := Finset.card_eq_three.mp h3
  have hfix : ∀ x, x ∈ σ.fixedPts ↔ σ.toP x = x := by intro x; simp [Collineation.fixedPts]
  have h0 : σ.toP P0 = P0 := (hfix P0).mp (by rw [hF]; simp)
  have h1 : σ.toP P1 = P1 := (hfix P1).mp (by rw [hF]; simp)
  have h2 : σ.toP P2 = P2 := (hfix P2).mp (by rw [hF]; simp)
  -- the sides
  obtain ⟨L2, ⟨h0L2, h1L2⟩, _⟩ := pl.line_through P0 P1 h01
  obtain ⟨L1, ⟨h0L1, h2L1⟩, _⟩ := pl.line_through P0 P2 h02
  obtain ⟨L0, ⟨h1L0, h2L0⟩, _⟩ := pl.line_through P1 P2 h12
  -- non-collinear
  have hncol : ¬ Collinear3 pl P0 P1 P2 := by
    rintro ⟨ℓ, a, b, c⟩
    have hℓ : σ.toL ℓ = ℓ := σ.fixed_line_of_fixed_points h0 h1 h01 a b
    have hsub : ({P0, P1, P2} : Finset P) ⊆ σ.fixedPts.filter fun x => pl.inc x ℓ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, hF]
      rcases hx with rfl | rfl | rfl
      · exact ⟨by simp, a⟩
      · exact ⟨by simp, b⟩
      · exact ⟨by simp, c⟩
    have hge : 3 ≤ (σ.fixedPts.filter fun x => pl.inc x ℓ).card := by
      calc 3 = ({P0, P1, P2} : Finset P).card := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
              Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        _ ≤ _ := Finset.card_le_card hsub
    have hle : (σ.fixedPts.filter fun x => pl.inc x ℓ).card ≤ 3 := by
      rw [← h3]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have h := card_fixed_on_line_two_or_nineteen pl σ hσP ℓ hℓ
    omega
  have hn0 : ¬ pl.inc P0 L0 := fun h => hncol ⟨L0, h, h1L0, h2L0⟩
  have hn1 : ¬ pl.inc P1 L1 := fun h => hncol ⟨L1, h0L1, h, h2L1⟩
  have hn2 : ¬ pl.inc P2 L2 := fun h => hncol ⟨L2, h0L2, h1L2, h⟩
  have hL01 : L0 ≠ L1 := fun h => hn1 (h ▸ h1L0)
  have hL02 : L0 ≠ L2 := fun h => hn2 (h ▸ h2L0)
  have hL12 : L1 ≠ L2 := fun h => hn2 (h ▸ h2L1)
  refine ⟨P0, P1, P2, L0, L1, L2, hF, h01, h02, h12, hncol, h1L0, h2L0, hn0, h0L1, h2L1, hn1,
    h0L2, h1L2, hn2, ?_, hL01, hL02, hL12⟩
  -- the fixed lines are exactly the three sides
  have hLfix : ∀ ℓ, σ.toL ℓ = ℓ ↔ ℓ ∈ σ.fixedLines := by intro ℓ; simp [Collineation.fixedLines]
  ext ℓ
  rw [← hLfix]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hℓ
    have h := card_fixed_on_line_two_or_nineteen pl σ hσP ℓ hℓ
    have hle : (σ.fixedPts.filter fun x => pl.inc x ℓ).card ≤ 3 := by
      rw [← h3]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have h2' : (σ.fixedPts.filter fun x => pl.inc x ℓ).card = 2 := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega :
      1 < (σ.fixedPts.filter fun x => pl.inc x ℓ).card)
    rw [Finset.mem_filter, hF] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    obtain ⟨hxF, hxℓ⟩ := hx
    obtain ⟨hyF, hyℓ⟩ := hy
    rcases hxF with rfl | rfl | rfl <;> rcases hyF with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (line_eq_of_two_points pl h01 hxℓ hyℓ h0L2 h1L2))
    · exact Or.inr (Or.inl (line_eq_of_two_points pl h02 hxℓ hyℓ h0L1 h2L1))
    · exact Or.inr (Or.inr (line_eq_of_two_points pl h01.symm hxℓ hyℓ h1L2 h0L2))
    · exact absurd rfl hxy
    · exact Or.inl (line_eq_of_two_points pl h12 hxℓ hyℓ h1L0 h2L0)
    · exact Or.inr (Or.inl (line_eq_of_two_points pl h02.symm hxℓ hyℓ h2L1 h0L1))
    · exact Or.inl (line_eq_of_two_points pl h12.symm hxℓ hyℓ h2L0 h1L0)
    · exact absurd rfl hxy
  · rintro (rfl | rfl | rfl)
    · exact σ.fixed_line_of_fixed_points h1 h2 h12 h1L0 h2L0
    · exact σ.fixed_line_of_fixed_points h0 h2 h02 h0L1 h2L1
    · exact σ.fixed_line_of_fixed_points h0 h1 h01 h0L2 h1L2

end Plane18
