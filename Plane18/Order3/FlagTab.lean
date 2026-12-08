import Plane18.Order3.Fixed

/-!
# Lemma `flagtab`: a collineation of order `3` fixing a flag

`main.tex` of `plane18-collineation-groups`, Lemma `flagtab`.  Let `σ ≠ 1`, `σ³ = 1`, fix a flag
`(Q, ℓ)` of a plane of order `18`, and let `k = |Fix(σ)|`.  With
`f_A` = fixed points on `ℓ` other than `Q`, `f_B` = fixed lines through `Q` other than `ℓ`,
`φ` = fixed points off `ℓ`, `φ*` = fixed lines not through `Q`, exactly one of

* (a) `Fix(σ)` is a subplane of order `3`; `(f_A, f_B) = (3, 3)`, `φ = φ* = 9`;
* (b) flag type with centre `Q`, axis `ℓ`; `(f_A, f_B) = (k-1, k-1)`, `φ = φ* = 0`;
* (c) flag type with axis `ℓ`, centre `≠ Q`, `k ≥ 7`; `(f_A, f_B) = (k-1, 0)`, `φ = 0`,
  `φ* = k-1`;
* (d) flag type with centre `Q`, axis `≠ ℓ`, `k ≥ 7`; `(f_A, f_B) = (0, k-1)`, `φ = k-1`, `φ* = 0`

holds, with `k ∈ {1, 7, 13, 19}`.  In particular `f_A ∈ {0, 3, 6, 12, 18}` and
`f_A = 3 ↔ f_B = 3 ↔` subplane type.  As in `Fixed.lean`, Bruck's theorem and Hughes' parity
(`|Fix(σ)|` odd) are hypotheses.

Also: in the subplane case every fixed line carries `4` fixed points and every fixed point lies
on `4` fixed lines (`Subplane.cnt_eq_four`, `Subplane.cntL_eq_four`).
-/

open Finset
open scoped Classical

namespace Plane18

namespace Order3

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

/-- `f = 1 + Σ_m (c(m) - 1)` over the fixed lines `m` through a fixed point `A`. -/
lemma card_fixedPts_eq_sum (σ : Collineation pl) {A : P} (hA : σ.toP A = A) :
    σ.fixedPts.card = 1 + ∑ m ∈ σ.fixedLines.filter (fun m => pl.inc A m), (cnt σ m - 1) := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := σ.fixedPts.erase A) (t := σ.fixedLines.filter fun m => pl.inc A m)
    (fun x m => pl.inc x m)
  have hL : ∀ x ∈ σ.fixedPts.erase A,
      (Finset.bipartiteAbove (fun x m => pl.inc x m)
        (σ.fixedLines.filter fun m => pl.inc A m) x).card = 1 := by
    intro x hx
    rw [Finset.mem_erase, mem_fixedPts] at hx
    obtain ⟨m, ⟨hAm, hxm⟩, huniq⟩ := pl.line_through A x (Ne.symm hx.1)
    rw [Finset.card_eq_one]
    refine ⟨m, ?_⟩
    ext m'
    simp only [Finset.bipartiteAbove, Finset.mem_filter, mem_fixedLines, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact huniq m' ⟨h2, h3⟩
    · rintro rfl
      exact ⟨⟨σ.fixed_line_of_fixed_points hA hx.2 (Ne.symm hx.1) hAm hxm, hAm⟩, hxm⟩
  have hR : ∀ m ∈ σ.fixedLines.filter (fun m => pl.inc A m),
      (Finset.bipartiteBelow (fun x m => pl.inc x m) (σ.fixedPts.erase A) m).card
        = cnt σ m - 1 := by
    intro m hm
    simp only [Finset.mem_filter, mem_fixedLines] at hm
    have e : Finset.bipartiteBelow (fun x m => pl.inc x m) (σ.fixedPts.erase A) m
        = (σ.fixedPts.filter fun x => pl.inc x m).erase A := by
      ext x
      simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [e, Finset.card_erase_of_mem (by simp [mem_fixedPts, hA, hm.2])]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Finset.card_erase_of_mem (mem_fixedPts.mpr hA)] at h
  have : 1 ≤ σ.fixedPts.card := Finset.card_pos.mpr ⟨A, mem_fixedPts.mpr hA⟩
  omega

/-! ### The subplane case -/

namespace Subplane

variable (σ : Collineation pl) (hS : pl.IsSubplane σ.fixedPts 3)
include hS

lemma cnt_le_four {m : L} : cnt σ m ≤ 4 := by
  by_cases h : 2 ≤ cnt σ m
  · exact (hS.line m h).le
  · omega

lemma cntL_ge_four {X : P} (hX : σ.toP X = X) : 4 ≤ cntL σ X := by
  have h := card_fixedPts_eq_sum σ hX
  rw [hS.card] at h
  have hle : ∑ m ∈ σ.fixedLines.filter (fun m => pl.inc X m), (cnt σ m - 1)
      ≤ ∑ m ∈ σ.fixedLines.filter (fun m => pl.inc X m), 3 :=
    Finset.sum_le_sum fun m _ => by have := cnt_le_four σ hS (m := m); omega
  rw [Finset.sum_const, smul_eq_mul] at hle
  unfold cntL
  omega

lemma exists_off {m : L} : ∃ X, σ.toP X = X ∧ ¬ pl.inc X m := by
  by_contra h
  push Not at h
  have : σ.fixedPts ⊆ σ.fixedPts.filter fun x => pl.inc x m := fun x hx => by
    simp only [Finset.mem_filter]; exact ⟨hx, h x (mem_fixedPts.mp hx)⟩
  have h1 := Finset.card_le_card this
  have h2 := cnt_le_four σ hS (m := m)
  rw [hS.card] at h1
  unfold cnt at h2
  omega

/-- In the subplane case every fixed line carries `4` fixed points. -/
lemma cnt_eq_four {m : L} (hm : σ.toL m = m) : cnt σ m = 4 := by
  obtain ⟨X, hX, hXm⟩ := exists_off σ hS (m := m)
  have := cntL_ge_four σ hS hX
  have e : cnt σ m = cntL σ X := σ.card_fixed_on_line_eq X hX m hm hXm
  have := cnt_le_four σ hS (m := m)
  omega

/-- In the subplane case every fixed point lies on `4` fixed lines. -/
lemma cntL_eq_four {X : P} (hX : σ.toP X = X) : cntL σ X = 4 := by
  have h := card_fixedPts_eq_sum σ hX
  rw [hS.card, Finset.sum_congr rfl (g := fun _ => 3) (fun m hm => by
    simp only [Finset.mem_filter, mem_fixedLines] at hm
    rw [cnt_eq_four σ hS hm.1])] at h
  rw [Finset.sum_const, smul_eq_mul] at h
  unfold cntL
  omega

end Subplane

/-! ### Lemma `flagtab` -/

/-- `f_A`: fixed points of `ℓ` other than `Q`. -/
noncomputable def fA (σ : Collineation pl) (Q : P) (ℓ : L) : ℕ :=
  (σ.fixedPts.filter fun x => pl.inc x ℓ ∧ x ≠ Q).card

/-- `f_B`: fixed lines through `Q` other than `ℓ`. -/
noncomputable def fB (σ : Collineation pl) (Q : P) (ℓ : L) : ℕ :=
  (σ.fixedLines.filter fun m => pl.inc Q m ∧ m ≠ ℓ).card

/-- `φ`: fixed points off `ℓ`. -/
noncomputable def phi (σ : Collineation pl) (ℓ : L) : ℕ :=
  (σ.fixedPts.filter fun x => ¬ pl.inc x ℓ).card

/-- `φ*`: fixed lines not through `Q`. -/
noncomputable def phiS (σ : Collineation pl) (Q : P) : ℕ :=
  (σ.fixedLines.filter fun m => ¬ pl.inc Q m).card

lemma fA_eq (σ : Collineation pl) {Q : P} {ℓ : L} (hQ : σ.toP Q = Q) (hQℓ : pl.inc Q ℓ) :
    fA σ Q ℓ = cnt σ ℓ - 1 := by
  unfold fA cnt
  rw [← Finset.card_erase_of_mem (a := Q) (s := σ.fixedPts.filter fun x => pl.inc x ℓ)
    (by simp [mem_fixedPts, hQ, hQℓ])]
  congr 1
  ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto

lemma fB_eq (σ : Collineation pl) {Q : P} {ℓ : L} (hℓ : σ.toL ℓ = ℓ) (hQℓ : pl.inc Q ℓ) :
    fB σ Q ℓ = cntL σ Q - 1 := by
  unfold fB cntL
  rw [← Finset.card_erase_of_mem (a := ℓ) (s := σ.fixedLines.filter fun m => pl.inc Q m)
    (by simp [mem_fixedLines, hℓ, hQℓ])]
  congr 1
  ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto

lemma phi_eq (σ : Collineation pl) (ℓ : L) : phi σ ℓ = σ.fixedPts.card - cnt σ ℓ := by
  unfold phi cnt
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]

lemma phiS_eq (σ : Collineation pl) (Q : P) : phiS σ Q = σ.fixedLines.card - cntL σ Q := by
  unfold phiS cntL
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]

/-- **Lemma `flagtab`.**  `σ ≠ 1`, `σ³ = 1`, fixing the flag `(Q, ℓ)` of a plane of order `18`
(Bruck and Hughes' parity as hypotheses), `k = |Fix(σ)|`: one of the four cases (a)–(d). -/
theorem flagtab (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (σ : Collineation pl) (hσ : σ.toP ^ 3 = 1) (hne : σ.toP ≠ 1)
    (hodd : Odd σ.fixedPts.card) {Q : P} {ℓ : L} (hQℓ : pl.inc Q ℓ) (hQ : σ.toP Q = Q)
    (hℓ : σ.toL ℓ = ℓ) :
    (pl.IsSubplane σ.fixedPts 3 ∧ fA σ Q ℓ = 3 ∧ fB σ Q ℓ = 3 ∧ phi σ ℓ = 9 ∧ phiS σ Q = 9) ∨
    (σ.fixedPts.card ∈ ({1, 7, 13, 19} : Finset ℕ) ∧
      fA σ Q ℓ = σ.fixedPts.card - 1 ∧ fB σ Q ℓ = σ.fixedPts.card - 1 ∧
      phi σ ℓ = 0 ∧ phiS σ Q = 0) ∨
    (σ.fixedPts.card ∈ ({7, 13, 19} : Finset ℕ) ∧
      fA σ Q ℓ = σ.fixedPts.card - 1 ∧ fB σ Q ℓ = 0 ∧
      phi σ ℓ = 0 ∧ phiS σ Q = σ.fixedPts.card - 1) ∨
    (σ.fixedPts.card ∈ ({7, 13, 19} : Finset ℕ) ∧
      fA σ Q ℓ = 0 ∧ fB σ Q ℓ = σ.fixedPts.card - 1 ∧
      phi σ ℓ = σ.fixedPts.card - 1 ∧ phiS σ Q = 0) := by
  have hfl := σ.card_fixedPts_eq_card_fixedLines (by norm_num)
  rw [fA_eq σ hQ hQℓ, fB_eq σ hℓ hQℓ, phi_eq, phiS_eq, ← hfl]
  rcases classification pl hBruck σ hσ hne hodd with hS | ⟨Q', ℓ', hQ'ℓ', hQ', hℓ', hpts, hlines, hk⟩
  · left
    refine ⟨hS, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Subplane.cnt_eq_four σ hS hℓ, Subplane.cntL_eq_four σ hS hQ, hS.card] <;> norm_num
  right
  -- all fixed points lie on `ℓ'`: `cnt ℓ' = k`; all fixed lines through `Q'`: `cntL Q' = k`
  have hcntℓ' : cnt σ ℓ' = σ.fixedPts.card := by
    unfold cnt; congr 1; ext x
    simp only [Finset.mem_filter, mem_fixedPts]
    exact ⟨fun h => h.1, fun h => ⟨h, hpts x h⟩⟩
  have hcntLQ' : cntL σ Q' = σ.fixedPts.card := by
    unfold cntL; rw [hfl]; congr 1; ext m
    simp only [Finset.mem_filter, mem_fixedLines]
    exact ⟨fun h => h.1, fun h => ⟨h, hlines m h⟩⟩
  have hQ'ℓ : pl.inc Q' ℓ := hlines ℓ hℓ
  have hQℓ' : pl.inc Q ℓ' := hpts Q hQ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
  by_cases hll : ℓ' = ℓ
  · subst hll
    by_cases hqq : Q' = Q
    · -- (b)
      subst hqq
      left
      exact ⟨hk, by rw [hcntℓ'], by rw [hcntLQ'], by rw [hcntℓ']; simp, by rw [hcntLQ']; simp⟩
    · -- (c): the only fixed line through `Q` is `ℓ'`
      right; left
      have hcntLQ : cntL σ Q = 1 := by
        unfold cntL
        rw [Finset.card_eq_one]
        refine ⟨ℓ', ?_⟩
        ext m
        simp only [Finset.mem_filter, mem_fixedLines, Finset.mem_singleton]
        constructor
        · rintro ⟨hm, hQm⟩
          exact line_eq_of_two_points pl (Ne.symm hqq) hQm (hlines m hm) hQℓ' hQ'ℓ'
        · rintro rfl; exact ⟨hℓ, hQℓ'⟩
      -- `k ≥ 2`: `Q ≠ Q'` are fixed
      have hk2 : 2 ≤ σ.fixedPts.card := by
        have : ({Q, Q'} : Finset P) ⊆ σ.fixedPts := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_fixedPts, *]
        have := Finset.card_le_card this
        rwa [Finset.card_pair (Ne.symm hqq)] at this
      refine ⟨by omega, by rw [hcntℓ'], by rw [hcntLQ], by rw [hcntℓ']; simp, by rw [hcntLQ]⟩
  · -- (d): `Q' = Q`, the only fixed point on `ℓ` is `Q`
    have hqq : Q' = Q := point_eq_of_two_lines pl hll hQ'ℓ' hQ'ℓ hQℓ' hQℓ
    subst hqq
    right; right
    have hcntℓ : cnt σ ℓ = 1 := by
      unfold cnt
      rw [Finset.card_eq_one]
      refine ⟨Q', ?_⟩
      ext x
      simp only [Finset.mem_filter, mem_fixedPts, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxℓ⟩
        exact point_eq_of_two_lines pl hll (hpts x hx) hxℓ hQ'ℓ' hQ'ℓ
      · rintro rfl; exact ⟨hQ, hQ'ℓ⟩
    -- `k ≥ 2`: `ℓ ≠ ℓ'` are fixed lines
    have hk2 : 2 ≤ σ.fixedPts.card := by
      rw [hfl]
      have : ({ℓ, ℓ'} : Finset L) ⊆ σ.fixedLines := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [mem_fixedLines, *]
      have := Finset.card_le_card this
      rwa [Finset.card_pair (Ne.symm hll)] at this
    refine ⟨by omega, by rw [hcntℓ], by rw [hcntLQ'], by rw [hcntℓ], by rw [hcntLQ']; simp⟩

/-- **Lemma `flagtab`, last statement.**  `f_A ∈ {0, 3, 6, 12, 18}`, and `f_A = 3` iff `σ` is of
subplane type iff `f_B = 3`. -/
theorem flagtab_fA (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (σ : Collineation pl) (hσ : σ.toP ^ 3 = 1) (hne : σ.toP ≠ 1)
    (hodd : Odd σ.fixedPts.card) {Q : P} {ℓ : L} (hQℓ : pl.inc Q ℓ) (hQ : σ.toP Q = Q)
    (hℓ : σ.toL ℓ = ℓ) :
    fA σ Q ℓ ∈ ({0, 3, 6, 12, 18} : Finset ℕ) ∧
      (fA σ Q ℓ = 3 ↔ pl.IsSubplane σ.fixedPts 3) ∧
      (fB σ Q ℓ = 3 ↔ pl.IsSubplane σ.fixedPts 3) := by
  rcases flagtab pl hBruck σ hσ hne hodd hQℓ hQ hℓ with
    ⟨hS, h1, h2, -, -⟩ | ⟨hk, h1, h2, -, -⟩ | ⟨hk, h1, h2, -, -⟩ | ⟨hk, h1, h2, -, -⟩
  · rw [h1, h2]; simp [hS]
  all_goals
    have hnS : ¬ pl.IsSubplane σ.fixedPts 3 := fun hS => by
      have := fA_eq σ hQ hQℓ
      rw [Subplane.cnt_eq_four σ hS hℓ] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rw [h1, h2]
    refine ⟨by omega, ⟨fun h => by omega, fun h => absurd h hnS⟩,
      ⟨fun h => by omega, fun h => absurd h hnS⟩⟩

end Order3

end Plane18
