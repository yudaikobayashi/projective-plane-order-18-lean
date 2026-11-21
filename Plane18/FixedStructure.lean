import Plane18.Homology

/-!
# The fixed structure of a collineation of order 17 in a plane of order 18

`f = 3`, using only counting modulo `17` (no Bruck subplane theorem is needed for `n = 18`,
`p = 17`: a fixed line carries `2` or `19` fixed points).
-/

open Finset Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
  (σ : Collineation pl)

namespace Collineation

/-- The line through two fixed points is fixed. -/
lemma fixed_line_of_fixed_points {x y : P} (hx : σ.toP x = x) (hy : σ.toP y = y) (hxy : x ≠ y)
    {m : L} (hxm : pl.inc x m) (hym : pl.inc y m) : σ.toL m = m := by
  obtain ⟨ℓ, _, huniq⟩ := pl.line_through x y hxy
  have h1 : pl.inc x (σ.toL m) := by
    have := (σ.inc_iff x m).mpr hxm; rwa [hx] at this
  have h2 : pl.inc y (σ.toL m) := by
    have := (σ.inc_iff y m).mpr hym; rwa [hy] at this
  rw [huniq _ ⟨h1, h2⟩, ← huniq m ⟨hxm, hym⟩]

/-- The intersection point of two fixed lines is fixed. -/
lemma fixed_point_of_fixed_lines {ℓ m : L} (hℓ : σ.toL ℓ = ℓ) (hm : σ.toL m = m) (hlm : ℓ ≠ m)
    {x : P} (hxℓ : pl.inc x ℓ) (hxm : pl.inc x m) : σ.toP x = x := by
  obtain ⟨y, _, huniq⟩ := pl.point_on ℓ m hlm
  have h1 : pl.inc (σ.toP x) ℓ := by
    have := (σ.inc_iff x ℓ).mpr hxℓ; rwa [hℓ] at this
  have h2 : pl.inc (σ.toP x) m := by
    have := (σ.inc_iff x m).mpr hxm; rwa [hm] at this
  rw [huniq _ ⟨h1, h2⟩, ← huniq x ⟨hxℓ, hxm⟩]

/-- Perspectivity from a fixed point `P0` off a fixed line `ℓ`: the fixed points of `ℓ` and the
fixed lines through `P0` are equinumerous. -/
lemma card_fixed_on_line_eq (P0 : P) (hP0 : σ.toP P0 = P0) (ℓ : L) (hℓ : σ.toL ℓ = ℓ)
    (hP0ℓ : ¬ pl.inc P0 ℓ) :
    (σ.fixedPts.filter fun x => pl.inc x ℓ).card
      = (σ.fixedLines.filter fun m => pl.inc P0 m).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := σ.fixedPts.filter fun x => pl.inc x ℓ) (t := σ.fixedLines.filter fun m => pl.inc P0 m)
    (fun x m => pl.inc x m)
  have hL : ∀ x ∈ σ.fixedPts.filter (fun x => pl.inc x ℓ),
      (Finset.bipartiteAbove (fun x m => pl.inc x m)
        (σ.fixedLines.filter fun m => pl.inc P0 m) x).card = 1 := by
    intro x hx
    simp only [Finset.mem_filter, Collineation.fixedPts, mem_univ, true_and] at hx
    have hne : P0 ≠ x := fun h => hP0ℓ (h ▸ hx.2)
    obtain ⟨m, ⟨hPm, hxm⟩, huniq⟩ := pl.line_through P0 x hne
    rw [Finset.card_eq_one]
    refine ⟨m, ?_⟩
    ext m'
    simp only [Finset.bipartiteAbove, Finset.mem_filter, Collineation.fixedLines, mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact huniq m' ⟨h2, h3⟩
    · rintro rfl
      exact ⟨⟨σ.fixed_line_of_fixed_points hP0 hx.1 hne hPm hxm, hPm⟩, hxm⟩
  have hR : ∀ m ∈ σ.fixedLines.filter (fun m => pl.inc P0 m),
      (Finset.bipartiteBelow (fun x m => pl.inc x m)
        (σ.fixedPts.filter fun x => pl.inc x ℓ) m).card = 1 := by
    intro m hm
    simp only [Finset.mem_filter, Collineation.fixedLines, mem_univ, true_and] at hm
    have hne : ℓ ≠ m := fun h => hP0ℓ (h ▸ hm.2)
    obtain ⟨x, ⟨hxℓ, hxm⟩, huniq⟩ := pl.point_on ℓ m hne
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.bipartiteBelow, Finset.mem_filter, Collineation.fixedPts, mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact huniq y ⟨h2, h3⟩
    · rintro rfl
      exact ⟨⟨σ.fixed_point_of_fixed_lines hℓ hm.1 hne hxℓ hxm, hxℓ⟩, hxm⟩
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR] at h
  simpa using h

end Collineation

/-- Three points on a common line. -/
def Collinear3 (pl : ProjectivePlane P L n) (x y z : P) : Prop :=
  ∃ ℓ : L, pl.inc x ℓ ∧ pl.inc y ℓ ∧ pl.inc z ℓ

/-- A fixed line carries `2` or `19` fixed points (`n = 18`, `p = 17`). -/
lemma card_fixed_on_line_two_or_nineteen (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσP : σ.toP ^ 17 = 1) (ℓ : L) (hℓ : σ.toL ℓ = ℓ) :
    (σ.fixedPts.filter fun x => pl.inc x ℓ).card = 2 ∨
      (σ.fixedPts.filter fun x => pl.inc x ℓ).card = 19 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := σ.card_fixed_on_line_modEq 17 hσP ℓ hℓ
  have hle : (σ.fixedPts.filter fun x => pl.inc x ℓ).card ≤ 19 := by
    calc (σ.fixedPts.filter fun x => pl.inc x ℓ).card
        ≤ (univ.filter fun x => pl.inc x ℓ).card :=
          Finset.card_le_card (fun x hx => by
            simp only [Finset.mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)
      _ = 19 := pl.card_on_line ℓ
  unfold Nat.ModEq at h
  omega

/-- If `X, Y, Z, W` are fixed points, with no three of `XYZ`, `XYW`, `XZW` collinear (and `Y,Z,W`
distinct from `X`), then at least three fixed lines pass through `X`. -/
lemma three_fixed_lines (σ : Collineation pl) {X Y Z W : P}
    (hX : σ.toP X = X) (hY : σ.toP Y = Y) (hZ : σ.toP Z = Z) (hW : σ.toP W = W)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W)
    (h1 : ¬ Collinear3 pl X Y Z) (h2 : ¬ Collinear3 pl X Y W) (h3 : ¬ Collinear3 pl X Z W) :
    3 ≤ (σ.fixedLines.filter fun m => pl.inc X m).card := by
  obtain ⟨m1, ⟨hm1X, hm1Y⟩, _⟩ := pl.line_through X Y hXY
  obtain ⟨m2, ⟨hm2X, hm2Z⟩, _⟩ := pl.line_through X Z hXZ
  obtain ⟨m3, ⟨hm3X, hm3W⟩, _⟩ := pl.line_through X W hXW
  have h12 : m1 ≠ m2 := fun h => h1 ⟨m1, hm1X, hm1Y, h ▸ hm2Z⟩
  have h13 : m1 ≠ m3 := fun h => h2 ⟨m1, hm1X, hm1Y, h ▸ hm3W⟩
  have h23 : m2 ≠ m3 := fun h => h3 ⟨m2, hm2X, hm2Z, h ▸ hm3W⟩
  have hsub : ({m1, m2, m3} : Finset L) ⊆ σ.fixedLines.filter fun m => pl.inc X m := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Collineation.fixedLines, mem_univ, true_and]
    rcases hm with rfl | rfl | rfl
    · exact ⟨σ.fixed_line_of_fixed_points hX hY hXY hm1X hm1Y, hm1X⟩
    · exact ⟨σ.fixed_line_of_fixed_points hX hZ hXZ hm2X hm2Z, hm2X⟩
    · exact ⟨σ.fixed_line_of_fixed_points hX hW hXW hm3X hm3W, hm3X⟩
  calc 3 = ({m1, m2, m3} : Finset L).card := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    _ ≤ _ := Finset.card_le_card hsub

lemma Collinear3.swap12 {x y z : P} (h : Collinear3 pl x y z) : Collinear3 pl y x z := by
  obtain ⟨ℓ, a, b, c⟩ := h; exact ⟨ℓ, b, a, c⟩

lemma Collinear3.swap23 {x y z : P} (h : Collinear3 pl x y z) : Collinear3 pl x z y := by
  obtain ⟨ℓ, a, b, c⟩ := h; exact ⟨ℓ, a, c, b⟩

/-- No four fixed points, no three collinear (a quadrangle), for `n = 18`, `p = 17`. -/
theorem no_fixed_quadrangle (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσP : σ.toP ^ 17 = 1) (hne : σ.toP ≠ 1) {A B C D : P}
    (hA : σ.toP A = A) (hB : σ.toP B = B) (hC : σ.toP C = C) (hD : σ.toP D = D)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hABC : ¬ Collinear3 pl A B C) (hABD : ¬ Collinear3 pl A B D)
    (hACD : ¬ Collinear3 pl A C D) (hBCD : ¬ Collinear3 pl B C D) : False := by
  -- at least three fixed lines through each of the four points
  have rA := three_fixed_lines σ hA hB hC hD hAB hAC hAD hABC hABD hACD
  have rB := three_fixed_lines σ hB hA hC hD hAB.symm hBC hBD
    (fun h => hABC h.swap12) (fun h => hABD h.swap12) hBCD
  have rC := three_fixed_lines σ hC hA hB hD hAC.symm hBC.symm hCD
    (fun h => hABC (by obtain ⟨ℓ, a, b, c⟩ := h; exact ⟨ℓ, b, c, a⟩))
    (fun h => hACD h.swap12) (fun h => hBCD h.swap12)
  have rD := three_fixed_lines σ hD hA hB hC hAD.symm hBD.symm hCD.symm
    (fun h => hABD (by obtain ⟨ℓ, a, b, c⟩ := h; exact ⟨ℓ, b, c, a⟩))
    (fun h => hACD (by obtain ⟨ℓ, a, b, c⟩ := h; exact ⟨ℓ, b, c, a⟩))
    (fun h => hBCD (by obtain ⟨ℓ, a, b, c⟩ := h; exact ⟨ℓ, b, c, a⟩))
  -- every fixed line carries 19 fixed points
  have key : ∀ ℓ : L, σ.toL ℓ = ℓ → (σ.fixedPts.filter fun x => pl.inc x ℓ).card = 19 := by
    intro ℓ hℓ
    have hoff : ∃ X, (X = B ∨ X = C ∨ X = D) ∧ ¬ pl.inc X ℓ := by
      by_contra hcon
      push Not at hcon
      exact hBCD ⟨ℓ, hcon B (Or.inl rfl), hcon C (Or.inr (Or.inl rfl)), hcon D (Or.inr (Or.inr rfl))⟩
    obtain ⟨X, hXmem, hXℓ⟩ := hoff
    have hXfix : σ.toP X = X := by rcases hXmem with rfl | rfl | rfl <;> assumption
    have hrX : 3 ≤ (σ.fixedLines.filter fun m => pl.inc X m).card := by
      rcases hXmem with rfl | rfl | rfl <;> assumption
    rw [σ.card_fixed_on_line_eq X hXfix ℓ hℓ hXℓ] at *
    have h := card_fixed_on_line_two_or_nineteen pl σ hσP ℓ hℓ
    rw [σ.card_fixed_on_line_eq X hXfix ℓ hℓ hXℓ] at h
    omega
  -- all lines through `A` are fixed
  obtain ⟨m, ⟨hmB, hmC⟩, _⟩ := pl.line_through B C hBC
  have hmfix : σ.toL m = m := σ.fixed_line_of_fixed_points hB hC hBC hmB hmC
  have hAm : ¬ pl.inc A m := fun h => hABC ⟨m, h, hmB, hmC⟩
  have hrA : (σ.fixedLines.filter fun m' => pl.inc A m').card = 19 := by
    rw [← σ.card_fixed_on_line_eq A hA m hmfix hAm]
    exact key m hmfix
  have hall : σ.fixedLines.filter (fun m' => pl.inc A m') = univ.filter fun m' => pl.inc A m' := by
    apply Finset.eq_of_subset_of_card_le
    · intro m' hm'
      simp only [Finset.mem_filter, mem_univ, true_and] at hm' ⊢
      exact hm'.2
    · rw [hrA, pl.card_through A]
  have hfixall : ∀ z : P, σ.toP z = z := by
    intro z
    by_cases hzA : z = A
    · rw [hzA]; exact hA
    · obtain ⟨m', ⟨hAm', hzm'⟩, _⟩ := pl.line_through A z (Ne.symm hzA)
      have hm'mem : m' ∈ σ.fixedLines.filter (fun m'' => pl.inc A m'') := by
        rw [hall]; simp [hAm']
      have hm'fix : σ.toL m' = m' := by
        simpa [Collineation.fixedLines] using (Finset.mem_filter.mp hm'mem).1
      have h19 := key m' hm'fix
      have heq : σ.fixedPts.filter (fun x => pl.inc x m') = univ.filter fun x => pl.inc x m' := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_filter, mem_univ, true_and] at hx ⊢
          exact hx.2
        · rw [h19, pl.card_on_line m']
      have : z ∈ σ.fixedPts.filter (fun x => pl.inc x m') := by
        rw [heq]; simp [hzm']
      simpa [Collineation.fixedPts] using (Finset.mem_filter.mp this).1
  apply hne
  ext z
  simpa using hfixall z

end Plane18
