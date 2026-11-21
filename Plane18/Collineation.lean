import Plane18.Plane

/-!
# Collineations of prime order

A collineation is a pair of permutations of points and lines preserving incidence.
Lemma `orbits` of the paper: if `σ^p = 1` for a prime `p`, then the number of fixed points is
`≡ n² + n + 1 (mod p)`, a fixed line carries `≡ n + 1 (mod p)` fixed points, the numbers of fixed
points and fixed lines agree, the line through two fixed points is fixed, and dually.
-/

open Finset Matrix Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

structure Collineation (pl : ProjectivePlane P L n) where
  toP : Equiv.Perm P
  toL : Equiv.Perm L
  inc_iff : ∀ (x : P) (ℓ : L), pl.inc (toP x) (toL ℓ) ↔ pl.inc x ℓ

namespace Collineation

variable {pl : ProjectivePlane P L n} (σ : Collineation pl)

/-- The set of fixed points. -/
noncomputable def fixedPts : Finset P := univ.filter fun x => σ.toP x = x

/-- The set of fixed lines. -/
noncomputable def fixedLines : Finset L := univ.filter fun ℓ => σ.toL ℓ = ℓ

/-- The number of fixed points is `≡ |P| (mod p)`. -/
theorem card_fixedPts_modEq (p : ℕ) [Fact p.Prime] (hσ : σ.toP ^ p = 1) :
    Fintype.card P ≡ σ.fixedPts.card [MOD p] := by
  have h := Equiv.Perm.card_fixedPoints_modEq (f := σ.toP) (p := p) (n := 1) (by
    have : (σ.toP : P → P)^[p] = id := by
      have := congrArg (fun g : Equiv.Perm P => (g : P → P)) hσ
      simpa [Equiv.Perm.coe_pow] using this
    simpa using this)
  have e : Fintype.card (Function.fixedPoints σ.toP) = σ.fixedPts.card := by
    rw [fixedPts, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (by intro x; simp [Function.IsFixedPt])
  rwa [e] at h

/-- Fixed points on a fixed line: their number is `≡ n + 1 (mod p)`. -/
theorem card_fixed_on_line_modEq (p : ℕ) [Fact p.Prime] (hσ : σ.toP ^ p = 1)
    (ℓ : L) (hℓ : σ.toL ℓ = ℓ) :
    n + 1 ≡ (σ.fixedPts.filter fun x => pl.inc x ℓ).card [MOD p] := by
  -- the permutation of the points of `ℓ`
  let S : Finset P := univ.filter fun x => pl.inc x ℓ
  have hS : ∀ x, x ∈ S ↔ pl.inc x ℓ := by intro x; simp [S]
  have hmap : ∀ x, pl.inc x ℓ → pl.inc (σ.toP x) ℓ := by
    intro x hx
    have := (σ.inc_iff x ℓ).mpr hx
    rwa [hℓ] at this
  let τ : Equiv.Perm {x // x ∈ S} :=
    (σ.toP).subtypePerm (by
      intro x
      rw [hS, hS]
      have := σ.inc_iff x ℓ
      rw [hℓ] at this
      exact this)
  have hτ : τ ^ p = 1 := by
    ext ⟨x, hx⟩
    have := congrArg (fun g : Equiv.Perm P => g x) hσ
    simpa [τ, Equiv.Perm.subtypePerm_pow] using this
  have h := Equiv.Perm.card_fixedPoints_modEq (f := τ) (p := p) (n := 1) (by
    have : (τ : {x // x ∈ S} → {x // x ∈ S})^[p] = id := by
      have := congrArg (fun g : Equiv.Perm {x // x ∈ S} => (g : _ → _)) hτ
      simpa [Equiv.Perm.coe_pow] using this
    simpa using this)
  have hc : Fintype.card {x // x ∈ S} = n + 1 := by
    simpa using pl.card_on_line ℓ
  have e : Fintype.card (Function.fixedPoints τ)
      = (σ.fixedPts.filter fun x => pl.inc x ℓ).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective (fun y => ⟨y.1.1, ?_⟩) ⟨?_, ?_⟩)
    · have hy := y.2
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply] at hy
      simp only [Finset.mem_filter, fixedPts, mem_univ, true_and]
      exact ⟨congrArg Subtype.val hy, (hS _).mp y.1.2⟩
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_filter, fixedPts, mem_univ, true_and] at hx
      refine ⟨⟨⟨x, (hS x).mpr hx.2⟩, ?_⟩, rfl⟩
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply]
      exact Subtype.ext hx.1
  rw [hc, e] at h
  exact h

/-- Double counting `T = #{(x, ℓ) : x, σx ∈ ℓ}`: `T = n f + v = n f_L + w`. -/
theorem card_fixedPts_eq_card_fixedLines (hn : 0 < n) :
    σ.fixedPts.card = σ.fixedLines.card := by
  let T : ℕ := ∑ x : P, (univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card
  have h1 : T = σ.fixedPts.card * (n + 1) + (Fintype.card P - σ.fixedPts.card) := by
    have : ∀ x : P, (univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card
        = if σ.toP x = x then n + 1 else 1 := by
      intro x
      rw [pl.card_lines_through x (σ.toP x)]
      by_cases h : σ.toP x = x
      · simp [h]
      · have : x ≠ σ.toP x := fun h' => h h'.symm
        simp [h, this]
    simp only [T, this]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [smul_eq_mul, mul_one]
    have hf : (univ.filter fun x => σ.toP x = x).card = σ.fixedPts.card := rfl
    have hg : (univ.filter fun x => ¬ σ.toP x = x).card = Fintype.card P - σ.fixedPts.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
      rfl
    rw [hf, hg, mul_comm]
  have h2 : T = σ.fixedLines.card * (n + 1) + (Fintype.card L - σ.fixedLines.card) := by
    have hswap : T = ∑ ℓ : L, (univ.filter fun x => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset P)) (t := (univ : Finset L))
        (fun x ℓ => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ)
    have hper : ∀ ℓ : L, (univ.filter fun x => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card
        = if σ.toL ℓ = ℓ then n + 1 else 1 := by
      intro ℓ
      have e : (univ.filter fun x => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ)
          = univ.filter fun x => pl.inc x ℓ ∧ pl.inc x ((σ.toL).symm ℓ) := by
        apply Finset.filter_congr
        intro x _
        have := σ.inc_iff x ((σ.toL).symm ℓ)
        simp only [Equiv.apply_symm_apply] at this
        rw [this]
      rw [e, pl.card_points_on ℓ ((σ.toL).symm ℓ)]
      have hiff : ℓ = (σ.toL).symm ℓ ↔ σ.toL ℓ = ℓ := by
        constructor
        · intro h
          have := congrArg σ.toL h
          rw [Equiv.apply_symm_apply] at this
          exact this
        · intro h
          exact (Equiv.eq_symm_apply σ.toL).mpr h
      by_cases h : σ.toL ℓ = ℓ
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [hswap]
    simp only [hper]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [smul_eq_mul, mul_one]
    have hf : (univ.filter fun ℓ => σ.toL ℓ = ℓ).card = σ.fixedLines.card := rfl
    have hg : (univ.filter fun ℓ => ¬ σ.toL ℓ = ℓ).card = Fintype.card L - σ.fixedLines.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
      rfl
    rw [hf, hg, mul_comm]
  have hv := pl.card_points
  have hw := pl.card_lines
  have hfle : σ.fixedPts.card ≤ Fintype.card P := Finset.card_le_univ _
  have hlle : σ.fixedLines.card ≤ Fintype.card L := Finset.card_le_univ _
  have hmul : σ.fixedPts.card * n = σ.fixedLines.card * n := by
    have e := h1.symm.trans h2
    rw [hv] at e hfle
    rw [hw] at e hlle
    zify [hfle, hlle] at e ⊢
    nlinarith [e]
  exact Nat.eq_of_mul_eq_mul_right hn hmul

end Collineation

end Plane18
