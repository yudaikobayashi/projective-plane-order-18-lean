import Mathlib

/-!
# Counting steps of Theorems `s35`, `s34`, `s33`, Lemma `m4` and Proposition `noF2`

`main.tex` of `plane18-collineation-groups`, Section "The Sylow 3-subgroup".  The group theory
and geometry that produce the numbers are not formalised here; the statements below are the
counting steps, with the produced data as hypotheses.

* **Theorem `s35`, "Counting"** (`card_le_three_of_weight_two`): a subspace of `𝔽₃³` all of whose
  non-zero vectors have weight `2` has at most `3` elements (so `|K₁| ≤ 3`).
* **Theorem `s34`** (`s34_count`): with `b ≤ 12`, `c ≤ 6` even, Burnside's condition
  `243 ∣ 324 + 3(6b + 12c)` fails.
* **Proposition `noF2`, step (e)** (`noF2_count`): `b ≤ 12`, `c ≤ 6`,
  `81 ∣ 324 + 6b + 12c` force `6b + 12c = 0`.
* **Lemma `m4`, step 5** (`m4_count`): `|N_m| + Σ_b (α_b² + (3 - α_b)²) = 45` over six blocks with
  `α_b ≤ 3` and `|N_m| ∈ {1, 3, 9}` force `|N_m| = 3`.
* **Theorem `s33`, case (3)** (`s33_case3_center`, `s33_case3_noncentral`): Burnside's lemma
  for a group `H` of order `9` acting on the `343` points: all eight non-identity elements with
  `13` fixed points is impossible; two elements with `13` and six with `k ∈ {1, 7, 13, 19}` fixed
  points is impossible.
-/

open Finset
open scoped Classical

namespace Plane18

namespace Order3

/-! ### Theorem `s35`: weight-`2` subspaces of `𝔽₃³` -/

/-- Weight of a vector of `𝔽₃³`. -/
noncomputable def wt (v : Fin 3 → ZMod 3) : ℕ := (univ.filter fun i => v i ≠ 0).card

/-- Weight in coordinates. -/
def wt3 (a b c : ZMod 3) : ℕ :=
  (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1)

lemma wt_eq (v : Fin 3 → ZMod 3) : wt v = wt3 (v 0) (v 1) (v 2) := by
  unfold wt wt3
  rw [Finset.card_filter, Fin.sum_univ_three]
  simp only [ite_not]

set_option maxRecDepth 100000 in
/-- Two weight-`2` vectors `u`, `v` such that `u + v` and `u + 2v` have weight `0` or `2`
satisfy `v = u` or `v = 2u` (checked over `𝔽₃⁶`). -/
lemma core3 : ∀ a b c d e f : ZMod 3, wt3 a b c = 2 → wt3 d e f = 2 →
    (wt3 (a + d) (b + e) (c + f) = 2 ∨ wt3 (a + d) (b + e) (c + f) = 0) →
    (wt3 (a + 2 * d) (b + 2 * e) (c + 2 * f) = 2 ∨ wt3 (a + 2 * d) (b + 2 * e) (c + 2 * f) = 0) →
    (d = a ∧ e = b ∧ f = c) ∨ (d = 2 * a ∧ e = 2 * b ∧ f = 2 * c) := by
  decide

lemma wt_eq_zero {v : Fin 3 → ZMod 3} (h : v = 0) : wt v = 0 := by
  subst h; simp [wt]

/-- **Theorem `s35`, counting step.**  A subspace `K ≤ 𝔽₃³` whose non-zero vectors all have
weight `2` has at most `3` elements. -/
theorem card_le_three_of_weight_two (K : Submodule (ZMod 3) (Fin 3 → ZMod 3))
    (hK : ∀ v ∈ K, v ≠ 0 → wt v = 2) : Nat.card K ≤ 3 := by
  have hwt : ∀ v ∈ K, wt v = 2 ∨ wt v = 0 := fun v hv => by
    by_cases h : v = 0
    · exact Or.inr (wt_eq_zero h)
    · exact Or.inl (hK v hv h)
  by_cases hex : ∃ u ∈ K, u ≠ 0
  · obtain ⟨u, hu, hu0⟩ := hex
    have hsub : (K : Set (Fin 3 → ZMod 3)) ⊆ {0, u, (2 : ZMod 3) • u} := by
      intro v hv
      by_cases hv0 : v = 0
      · simp [hv0]
      have h1 := hwt (u + v) (K.add_mem hu hv)
      have h2 := hwt (u + (2 : ZMod 3) • v) (K.add_mem hu (K.smul_mem _ hv))
      rw [wt_eq] at h1 h2
      have hu2 := hK u hu hu0
      have hv2 := hK v hv hv0
      rw [wt_eq] at hu2 hv2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rcases core3 _ _ _ _ _ _ hu2 hv2 h1 h2 with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · right; left
        funext i; fin_cases i <;> simp [e0, e1, e2]
      · right; right
        funext i; fin_cases i <;> simp [e0, e1, e2]
    calc Nat.card K = (K : Set (Fin 3 → ZMod 3)).ncard := (Nat.card_coe_set_eq _)
      _ ≤ ({0, u, (2 : ZMod 3) • u} : Set (Fin 3 → ZMod 3)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 3 := by
          refine (Set.ncard_insert_le _ _).trans ?_
          refine (Nat.succ_le_succ (Set.ncard_insert_le _ _)).trans ?_
          simp
  · push Not at hex
    have : (K : Set (Fin 3 → ZMod 3)) ⊆ {0} := fun v hv => hex v hv
    calc Nat.card K = (K : Set (Fin 3 → ZMod 3)).ncard := (Nat.card_coe_set_eq _)
      _ ≤ ({0} : Set (Fin 3 → ZMod 3)).ncard := Set.ncard_le_ncard this (Set.toFinite _)
      _ ≤ 3 := by simp

/-! ### Theorem `s34` and Proposition `noF2`(e) -/

/-- **Theorem `s34`, final count.**  `Σ = 6b + 12c` with `b ≤ 12`, `c ≤ 6` even: the number
`(324 + 3Σ)/243` of orbits on the points off `ℓ` is not an integer. -/
theorem s34_count (b c : ℕ) (hb : b ≤ 12) (hc : c ≤ 6) (hbe : Even b) (hce : Even c)
    (h : 243 ∣ 324 + 3 * (6 * b + 12 * c)) : False := by
  obtain ⟨b', rfl⟩ := hbe
  obtain ⟨c', rfl⟩ := hce
  omega

/-- **Proposition `noF2`, step (e).**  `Σ = 6b + 12c` with `b ≤ 12`, `c ≤ 6` and
`81 ∣ 324 + Σ` (Burnside) force `Σ = 0`. -/
theorem noF2_count (b c : ℕ) (hb : b ≤ 12) (hc : c ≤ 6) (h : 81 ∣ 324 + (6 * b + 12 * c)) :
    6 * b + 12 * c = 0 := by
  omega

/-! ### Lemma `m4`, step 5 -/

/-- **Lemma `m4`, step 5.** -/
theorem m4_count (α : Fin 6 → ℕ) (hα : ∀ i, α i ≤ 3) (s : ℕ)
    (hs : s + ∑ i, (α i ^ 2 + (3 - α i) ^ 2) = 45) (hs' : s = 1 ∨ s = 3 ∨ s = 9) : s = 3 := by
  have hterm : ∀ i, (α i ^ 2 + (3 - α i) ^ 2) % 4 = 1 := fun i => by
    have := hα i
    interval_cases (α i) <;> norm_num
  have hmod : (∑ i, (α i ^ 2 + (3 - α i) ^ 2)) % 4 = 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => hterm i)]
    simp
  omega

/-! ### Theorem `s33`, case (3) -/

section burnside

variable {H X : Type*} [Group H] [Fintype H] [MulAction H X] [Fintype X]

/-- Burnside's lemma: `|H|` divides `Σ_g |Fix(g)|`. -/
lemma card_dvd_sum_fixedBy :
    Fintype.card H ∣ ∑ g : H, Fintype.card (MulAction.fixedBy X g) := by
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  exact Dvd.intro_left _ rfl

omit [Fintype H] in
lemma card_fixedBy_one : Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => by simp))]

/-- **Theorem `s33`, case (3), `Z(P) = H`.**  A group of order `9` acting on `343` points with
every non-identity element fixing `13` points does not exist (`9 ∤ 343 + 8 · 13 = 447`). -/
theorem s33_case3_center (hH : Fintype.card H = 9) (hX : Fintype.card X = 343)
    (hfix : ∀ g : H, g ≠ 1 → Fintype.card (MulAction.fixedBy X g) = 13) : False := by
  have hd := card_dvd_sum_fixedBy (H := H) (X := X)
  rw [← Finset.add_sum_erase _ _ (mem_univ (1 : H)), card_fixedBy_one, hX,
    Finset.sum_congr rfl (g := fun _ => 13) (fun g hg => hfix g (Finset.ne_of_mem_erase hg)),
    Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, hH] at hd
  norm_num at hd

/-- **Theorem `s33`, case (3), `Z(P) = ⟨z⟩`.**  A group of order `9` acting on `343` points in
which `z ≠ z⁻¹` fix `13` points and the other six non-identity elements fix `k ∈ {1,7,13,19}`
points does not exist (`9 ∤ 369 + 6k`). -/
theorem s33_case3_noncentral (hH : Fintype.card H = 9) (hX : Fintype.card X = 343) (z : H)
    (hz1 : z ≠ 1) (hzz : z ≠ z⁻¹) (k : ℕ) (hk : k = 1 ∨ k = 7 ∨ k = 13 ∨ k = 19)
    (hz : Fintype.card (MulAction.fixedBy X z) = 13)
    (hz' : Fintype.card (MulAction.fixedBy X z⁻¹) = 13)
    (hfix : ∀ g : H, g ≠ 1 → g ≠ z → g ≠ z⁻¹ → Fintype.card (MulAction.fixedBy X g) = k) :
    False := by
  have hd := card_dvd_sum_fixedBy (H := H) (X := X)
  have hz1' : z⁻¹ ≠ 1 := inv_ne_one.mpr hz1
  set T : Finset H := {1, z, z⁻¹} with hT
  have hTc : T.card = 3 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [Ne.symm hz1, Ne.symm hz1']),
      Finset.card_pair hzz]
  rw [← Finset.sum_add_sum_compl T] at hd
  have hTsum : ∑ g ∈ T, Fintype.card (MulAction.fixedBy X g) = 343 + 13 + 13 := by
    rw [hT, Finset.sum_insert (by simp [Ne.symm hz1, Ne.symm hz1']), Finset.sum_pair hzz,
      card_fixedBy_one, hX, hz, hz']; ring
  have hrest : ∑ g ∈ Tᶜ, Fintype.card (MulAction.fixedBy X g) = 6 * k := by
    rw [Finset.sum_congr rfl (g := fun _ => k) (fun g hg => by
      simp only [hT, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      exact hfix g hg.1 hg.2.1 hg.2.2), Finset.sum_const, Finset.card_compl, hTc, hH]
    simp
  rw [hTsum, hrest, hH] at hd
  omega

end burnside

end Order3

end Plane18
