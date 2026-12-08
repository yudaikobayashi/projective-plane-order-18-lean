import Plane18.FixedStructure
import Plane18.Partial.Invariant

/-!
# Fixed structures of a collineation of order `3` (Proposition `o3:types`, Lemma `coll` for `p = 3`)

`main.tex` of `plane18-collineation-groups`, Proposition `o3:types` (= Lemma `coll`, `p = 3`):
a collineation `σ ≠ 1` of order `3` of a plane of order `18` is of exactly one of the types

* **(S)** `Fix(σ)` is a subplane of order `3` (`13` fixed points, `13` fixed lines);
* **(flag)** there is a flag `(Q, ℓ)` such that every fixed point lies on `ℓ`, every fixed line
  passes through `Q`, and `k = |Fix(σ)| ∈ {1, 7, 13, 19}`; for `k = 19`, `σ` fixes every point of
  `ℓ` and every line through `Q` (an elation, type E).

Quoted facts enter as hypotheses (no axiom is added):
* **Bruck** (`pl.BruckProperty`, as in `Partial/Invariant.lean`);
* **Hughes** (Lemma `par9` with `e = 1`): `|Fix(σ)|` is odd (`hodd`).  The algebraic core of
  `par9` is `SmallWords/Par9.lean`; its plane-level construction is not formalised.

Also here: the dual plane (`ProjectivePlane.dualPlane`, `Collineation.dual`), and
`toL_pow_eq_one` (`σ_P^k = 1 ⇒ σ_L^k = 1`).
-/

open Finset
open scoped Classical

namespace Plane18

namespace Order3

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-! ### The dual plane -/

/-- The dual plane: lines as points. -/
def dualPlane (pl : ProjectivePlane P L n) : ProjectivePlane L P n where
  inc ℓ x := pl.inc x ℓ
  line_through ℓ m h := pl.point_on ℓ m h
  point_on x y h := pl.line_through x y h
  card_on_line x := pl.card_through x
  card_through ℓ := pl.card_on_line ℓ
  card_points := pl.card_lines
  card_lines := pl.card_points

/-- The dual of a collineation. -/
def dualColl {pl : ProjectivePlane P L n} (σ : Collineation pl) : Collineation (dualPlane pl) where
  toP := σ.toL
  toL := σ.toP
  inc_iff ℓ x := σ.inc_iff x ℓ

@[simp] lemma dualPlane_inc (pl : ProjectivePlane P L n) (ℓ : L) (x : P) :
    (dualPlane pl).inc ℓ x ↔ pl.inc x ℓ := Iff.rfl

lemma dual_fixedPts {pl : ProjectivePlane P L n} (σ : Collineation pl) :
    (dualColl σ).fixedPts = σ.fixedLines := rfl

lemma dual_fixedLines {pl : ProjectivePlane P L n} (σ : Collineation pl) :
    (dualColl σ).fixedLines = σ.fixedPts := rfl

/-! ### Powers -/

variable {pl : ProjectivePlane P L n}

lemma inc_pow (σ : Collineation pl) (k : ℕ) (x : P) (ℓ : L) :
    pl.inc ((σ.toP ^ k) x) ((σ.toL ^ k) ℓ) ↔ pl.inc x ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, σ.inc_iff, ih]

/-- Two distinct points on every line (`n ≥ 1`). -/
lemma exists_two_on_line (hn : 1 ≤ n) (ℓ : L) : ∃ x y : P, x ≠ y ∧ pl.inc x ℓ ∧ pl.inc y ℓ := by
  have h : 1 < (univ.filter fun x => pl.inc x ℓ).card := by rw [pl.card_on_line]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  exact ⟨x, y, hxy, by simpa using hx, by simpa using hy⟩

/-- `σ_P^k = 1` forces `σ_L^k = 1`. -/
lemma toL_pow_eq_one (hn : 1 ≤ n) (σ : Collineation pl) {k : ℕ} (hk : σ.toP ^ k = 1) :
    σ.toL ^ k = 1 := by
  ext ℓ
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_two_on_line (pl := pl) hn ℓ
  have hx' : pl.inc x ((σ.toL ^ k) ℓ) := by
    have := (inc_pow σ k x ℓ).mpr hx; rwa [hk, Equiv.Perm.one_apply] at this
  have hy' : pl.inc y ((σ.toL ^ k) ℓ) := by
    have := (inc_pow σ k y ℓ).mpr hy; rwa [hk, Equiv.Perm.one_apply] at this
  obtain ⟨m, _, huniq⟩ := pl.line_through x y hxy
  simp only [Equiv.Perm.one_apply]
  rw [huniq _ ⟨hx', hy'⟩, ← huniq ℓ ⟨hx, hy⟩]

/-! ### Counting fixed elements -/

/-- Number of fixed points on a line. -/
noncomputable abbrev cnt (σ : Collineation pl) (ℓ : L) : ℕ :=
  (σ.fixedPts.filter fun x => pl.inc x ℓ).card

/-- Number of fixed lines through a point. -/
noncomputable abbrev cntL (σ : Collineation pl) (x : P) : ℕ :=
  (σ.fixedLines.filter fun m => pl.inc x m).card

lemma mem_fixedPts {σ : Collineation pl} {x : P} : x ∈ σ.fixedPts ↔ σ.toP x = x := by
  simp [Collineation.fixedPts]

lemma mem_fixedLines {σ : Collineation pl} {ℓ : L} : ℓ ∈ σ.fixedLines ↔ σ.toL ℓ = ℓ := by
  simp [Collineation.fixedLines]

lemma cnt_le (σ : Collineation pl) (ℓ : L) : cnt σ ℓ ≤ n + 1 := by
  rw [← pl.card_on_line ℓ]
  exact Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)

/-- Two fixed lines with a common fixed point off both carry equally many fixed points. -/
lemma cnt_eq_of_off (σ : Collineation pl) {ℓ m : L} (hℓ : σ.toL ℓ = ℓ) (hm : σ.toL m = m)
    {X : P} (hX : σ.toP X = X) (hXℓ : ¬ pl.inc X ℓ) (hXm : ¬ pl.inc X m) :
    cnt σ ℓ = cnt σ m := by
  unfold cnt
  rw [σ.card_fixed_on_line_eq X hX ℓ hℓ hXℓ, σ.card_fixed_on_line_eq X hX m hm hXm]

/-- `f - 1 = Σ` over the fixed lines through a fixed point `A` of the other fixed points on them:
if every fixed line through `A` carries `c` fixed points, `f = 1 + c' (c - 1)` with `c'` the number
of these lines. -/
lemma card_fixedPts_eq (σ : Collineation pl) {A : P} (hA : σ.toP A = A) (c : ℕ)
    (hc : ∀ m, σ.toL m = m → pl.inc A m → cnt σ m = c) :
    σ.fixedPts.card = 1 + cntL σ A * (c - 1) := by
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
      (Finset.bipartiteBelow (fun x m => pl.inc x m) (σ.fixedPts.erase A) m).card = c - 1 := by
    intro m hm
    simp only [Finset.mem_filter, mem_fixedLines] at hm
    have e : Finset.bipartiteBelow (fun x m => pl.inc x m) (σ.fixedPts.erase A) m
        = (σ.fixedPts.filter fun x => pl.inc x m).erase A := by
      ext x
      simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [e, Finset.card_erase_of_mem (by simp [mem_fixedPts, hA, hm.2])]
    have := hc m hm.1 hm.2
    simp only [cnt] at this
    rw [this]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Finset.card_erase_of_mem (mem_fixedPts.mpr hA)] at h
  have : 1 ≤ σ.fixedPts.card := Finset.card_pos.mpr ⟨A, mem_fixedPts.mpr hA⟩
  unfold cntL
  omega

/-! ### The subplane case -/

section subplane

variable (σ : Collineation pl) {A B C D : P}
  (hA : σ.toP A = A) (hB : σ.toP B = B) (hC : σ.toP C = C) (hD : σ.toP D = D)
  (hAB : A ≠ B) (hAC : A ≠ C)
  (h1 : ¬ Collinear3 pl A B C) (h2 : ¬ Collinear3 pl A B D) (h3 : ¬ Collinear3 pl A C D)
  (h4 : ¬ Collinear3 pl B C D)

include hA hB hC hD hAB hAC h1 h2 h3 h4

/-- In presence of a fixed quadrangle, all fixed lines carry the same number of fixed points. -/
lemma cnt_const :
    ∃ c : ℕ, ∀ ℓ : L, σ.toL ℓ = ℓ → cnt σ ℓ = c := by
  obtain ⟨mAB, ⟨hAmAB, hBmAB⟩, _⟩ := pl.line_through A B hAB
  obtain ⟨mAC, ⟨hAmAC, hCmAC⟩, _⟩ := pl.line_through A C hAC
  have fAB := σ.fixed_line_of_fixed_points hA hB hAB hAmAB hBmAB
  have fAC := σ.fixed_line_of_fixed_points hA hC hAC hAmAC hCmAC
  have hCAB : ¬ pl.inc C mAB := fun h => h1 ⟨mAB, hAmAB, hBmAB, h⟩
  have hDAB : ¬ pl.inc D mAB := fun h => h2 ⟨mAB, hAmAB, hBmAB, h⟩
  have hDAC : ¬ pl.inc D mAC := fun h => h3 ⟨mAC, hAmAC, hCmAC, h⟩
  have hBAC : ¬ pl.inc B mAC := fun h => h1 ⟨mAC, hAmAC, h, hCmAC⟩
  have eAC : cnt σ mAC = cnt σ mAB := cnt_eq_of_off σ fAC fAB hD hDAC hDAB
  refine ⟨cnt σ mAB, fun ℓ hℓ => ?_⟩
  by_cases hCℓ : pl.inc C ℓ
  · by_cases hDℓ : pl.inc D ℓ
    · -- ℓ = CD; B is off ℓ and off AC
      have hBℓ : ¬ pl.inc B ℓ := fun h => h4 ⟨ℓ, h, hCℓ, hDℓ⟩
      rw [cnt_eq_of_off σ hℓ fAC hB hBℓ hBAC, eAC]
    · rw [cnt_eq_of_off σ hℓ fAB hD hDℓ hDAB]
  · exact cnt_eq_of_off σ hℓ fAB hC hCℓ hCAB

end subplane

/-! ### The classification -/

/-- **Proposition `o3:types`, subplane part.** A collineation `σ ≠ 1` with `σ³ = 1` of a plane of
order `18` satisfying Bruck's theorem whose fixed points contain a quadrangle fixes a subplane of
order `3`. -/
theorem isSubplane_of_quad (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (σ : Collineation pl) (hσ : σ.toP ^ 3 = 1) (hne : σ.toP ≠ 1) {A B C D : P}
    (hA : σ.toP A = A) (hB : σ.toP B = B) (hC : σ.toP C = C) (hD : σ.toP D = D)
    (hAB : A ≠ B) (hAC : A ≠ C) (_hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (h1 : ¬ Collinear3 pl A B C) (h2 : ¬ Collinear3 pl A B D) (h3 : ¬ Collinear3 pl A C D)
    (h4 : ¬ Collinear3 pl B C D) : pl.IsSubplane σ.fixedPts 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨c, hc⟩ := cnt_const σ hA hB hC hD hAB hAC h1 h2 h3 h4
  obtain ⟨mBC, ⟨hBmBC, hCmBC⟩, _⟩ := pl.line_through B C hBC
  have fBC := σ.fixed_line_of_fixed_points hB hC hBC hBmBC hCmBC
  have hAmBC : ¬ pl.inc A mBC := fun h => h1 ⟨mBC, h, hBmBC, hCmBC⟩
  -- number of fixed lines through `A` is `c`
  have hcA : cntL σ A = c := by
    unfold cntL
    rw [← σ.card_fixed_on_line_eq A hA mBC fBC hAmBC]
    exact hc mBC fBC
  have hf : σ.fixedPts.card = 1 + c * (c - 1) := by
    rw [card_fixedPts_eq σ hA c (fun m hm _ => hc m hm), hcA]
  -- `c ≡ 1 (mod 3)` and `c ≤ 19`
  have hmod : 19 ≡ c [MOD 3] := by
    have := σ.card_fixed_on_line_modEq 3 hσ mBC fBC
    have h' := hc mBC fBC
    simp only [cnt] at h'
    rwa [h'] at this
  have hc19 : c ≤ 19 := hc mBC fBC ▸ cnt_le σ mBC
  -- `c ≥ 2` (B, C on BC)
  have hc2 : 2 ≤ c := by
    rw [← hc mBC fBC]
    have : ({B, C} : Finset P) ⊆ σ.fixedPts.filter fun x => pl.inc x mBC := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [mem_fixedPts, *]
    have := Finset.card_le_card this
    rwa [Finset.card_pair hBC] at this
  -- `c ≠ 19`: otherwise every point is fixed
  have hc19' : c ≠ 19 := by
    intro h
    apply hne
    have hall : σ.fixedPts = univ := by
      apply Finset.eq_univ_of_card
      rw [hf, h, pl.card_points]
      norm_num
    ext x
    have : x ∈ σ.fixedPts := hall ▸ mem_univ x
    simpa [mem_fixedPts] using this
  have hS : pl.IsSubplane σ.fixedPts (c - 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hf]
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    · intro ℓ hℓ
      have h2' : 1 < (σ.fixedPts.filter fun x => pl.inc x ℓ).card := hℓ
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2'
      simp only [Finset.mem_filter, mem_fixedPts] at hx hy
      have := hc ℓ (σ.fixed_line_of_fixed_points hx.1 hy.1 hxy hx.2 hy.2)
      show cnt σ ℓ = c - 1 + 1
      omega
    · intro ℓ ℓ' hne' hℓ hℓ'
      have fix : ∀ m : L, 2 ≤ pl.meet σ.fixedPts m → σ.toL m = m := by
        intro m hm
        have h2' : 1 < (σ.fixedPts.filter fun x => pl.inc x m).card := hm
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2'
        simp only [Finset.mem_filter, mem_fixedPts] at hx hy
        exact σ.fixed_line_of_fixed_points hx.1 hy.1 hxy hx.2 hy.2
      obtain ⟨x, ⟨hxℓ, hxℓ'⟩, _⟩ := pl.point_on ℓ ℓ' hne'
      exact ⟨x, mem_fixedPts.mpr
        (σ.fixed_point_of_fixed_lines (fix ℓ hℓ) (fix ℓ' hℓ') hne' hxℓ hxℓ'), hxℓ, hxℓ'⟩
  unfold Nat.ModEq at hmod
  rcases hBruck σ.fixedPts (c - 1) hS (by omega) (by omega) with h | h
  · exfalso
    have : c - 1 ≤ 4 := by nlinarith
    interval_cases hc' : c - 1 <;> omega
  · have : c - 1 ≤ 3 := by nlinarith
    have : c = 4 := by omega
    rw [this] at hS
    exact hS

/-- **Proposition `o3:types`, flag part.** If the fixed points of `σ` (`σ³ = 1`, `n = 18`) contain
no quadrangle, there is a flag `(Q, ℓ)` with all fixed points on `ℓ` and all fixed lines
through `Q`. -/
theorem exists_flag (pl : ProjectivePlane P L 18) (σ : Collineation pl) (hσ : σ.toP ^ 3 = 1)
    (hnq : NoFixedQuad σ) :
    ∃ (Q : P) (ℓ : L), pl.inc Q ℓ ∧ σ.toP Q = Q ∧ σ.toL ℓ = ℓ ∧
      (∀ x, σ.toP x = x → pl.inc x ℓ) ∧ (∀ m, σ.toL m = m → pl.inc Q m) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hmodf := σ.card_fixedPts_modEq 3 hσ
  rw [pl.card_points] at hmodf
  unfold Nat.ModEq at hmodf
  have hfl := σ.card_fixedPts_eq_card_fixedLines (by norm_num)
  have hline : ∀ m, σ.toL m = m → cnt σ m % 3 = 1 := by
    intro m hm
    have := σ.card_fixed_on_line_modEq 3 hσ m hm
    unfold Nat.ModEq at this
    unfold cnt; omega
  -- some fixed point
  have hf1 : 1 ≤ σ.fixedPts.card := by omega
  by_cases hf2 : 2 ≤ σ.fixedPts.card
  · -- all fixed points lie on one line
    obtain ⟨m, Q', hmQ⟩ := exists_line_point σ hnq hf2
    have hcol : ∃ ℓ : L, σ.toL ℓ = ℓ ∧ ∀ x, σ.toP x = x → pl.inc x ℓ := by
      by_cases hall : ∀ x, σ.toP x = x → pl.inc x m
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < σ.fixedPts.card by omega)
        rw [mem_fixedPts] at hx hy
        exact ⟨m, σ.fixed_line_of_fixed_points hx hy hxy (hall x hx) (hall y hy), hall⟩
      · exfalso
        push Not at hall
        obtain ⟨z, hz, hzm⟩ := hall
        have hzQ : z = Q' := (hmQ z hz).resolve_left hzm
        subst hzQ
        -- the fixed points other than `z` lie on `m`
        have hsub : σ.fixedPts.erase z ⊆ σ.fixedPts.filter fun x => pl.inc x m := by
          intro x hx
          rw [Finset.mem_erase, mem_fixedPts] at hx
          simp only [Finset.mem_filter, mem_fixedPts]
          exact ⟨hx.2, (hmQ x hx.2).resolve_right hx.1⟩
        -- at least `2` of them (`f ≥ 4`)
        have hf4 : 4 ≤ σ.fixedPts.card := by omega
        have h3 : 3 ≤ cnt σ m := by
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (mem_fixedPts.mpr hz)] at this
          unfold cnt; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < cnt σ m by omega)
        simp only [Finset.mem_filter, mem_fixedPts] at hx
        have hxz : z ≠ x := fun h => hzm (h ▸ hx.2)
        obtain ⟨k, ⟨hzk, hxk⟩, _⟩ := pl.line_through z x hxz
        have fk := σ.fixed_line_of_fixed_points hz hx.1 hxz hzk hxk
        have hkm : k ≠ m := fun h => hzm (h ▸ hzk)
        -- `k` carries exactly the fixed points `z`, `x`
        have hk2 : cnt σ k = 2 := by
          have e : (σ.fixedPts.filter fun y => pl.inc y k) = {z, x} := by
            ext y
            simp only [Finset.mem_filter, mem_fixedPts, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hy, hyk⟩
              rcases hmQ y hy with hym | rfl
              · right
                obtain ⟨w, _, hw⟩ := pl.point_on k m hkm
                rw [hw y ⟨hyk, hym⟩, hw x ⟨hxk, hx.2⟩]
              · left; rfl
            · rintro (rfl | rfl)
              · exact ⟨hz, hzk⟩
              · exact ⟨hx.1, hxk⟩
          unfold cnt; rw [e, Finset.card_pair hxz]
        have := hline k fk
        omega
    obtain ⟨ℓ, hℓ, hallℓ⟩ := hcol
    -- a fixed line `m ≠ ℓ` exists, as there are `f ≥ 2` fixed lines
    have hfL : 1 < σ.fixedLines.card := by omega
    obtain ⟨m1, hm1, m2, hm2, hm12⟩ := Finset.one_lt_card.mp hfL
    rw [mem_fixedLines] at hm1 hm2
    obtain ⟨m, hm, hmℓ⟩ : ∃ m, σ.toL m = m ∧ m ≠ ℓ := by
      by_cases h : m1 = ℓ
      · exact ⟨m2, hm2, fun h' => hm12 (h.trans h'.symm)⟩
      · exact ⟨m1, hm1, h⟩
    obtain ⟨Q, ⟨hQm, hQℓ⟩, _⟩ := pl.point_on m ℓ hmℓ
    have hQ : σ.toP Q = Q := σ.fixed_point_of_fixed_lines hm hℓ hmℓ hQm hQℓ
    refine ⟨Q, ℓ, hQℓ, hQ, hℓ, hallℓ, fun m' hm' => ?_⟩
    by_cases h' : m' = ℓ
    · exact h' ▸ hQℓ
    by_cases h'' : m' = m
    · exact h'' ▸ hQm
    -- `m' ∩ ℓ = Q`: else `m ∩ m'` is a fixed point off `ℓ`
    obtain ⟨y, ⟨hym, hym'⟩, _⟩ := pl.point_on m m' (Ne.symm h'')
    have hy : σ.toP y = y := σ.fixed_point_of_fixed_lines hm hm' (Ne.symm h'') hym hym'
    have hyℓ := hallℓ y hy
    obtain ⟨w, _, hw⟩ := pl.point_on m ℓ hmℓ
    rw [hw y ⟨hym, hyℓ⟩, ← hw Q ⟨hQm, hQℓ⟩] at hym'
    exact hym'
  · -- exactly one fixed point and one fixed line
    have hf : σ.fixedPts.card = 1 := by omega
    obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hf
    obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp (hfl ▸ hf)
    have hQf : σ.toP Q = Q := mem_fixedPts.mp (hQ ▸ Finset.mem_singleton_self Q)
    have hℓf : σ.toL ℓ = ℓ := mem_fixedLines.mp (hℓ ▸ Finset.mem_singleton_self ℓ)
    have hptsQ : ∀ x, σ.toP x = x → x = Q := fun x hx => by
      have := mem_fixedPts.mpr hx; rw [hQ] at this; simpa using this
    have hlinesℓ : ∀ m, σ.toL m = m → m = ℓ := fun m hm => by
      have := mem_fixedLines.mpr hm; rw [hℓ] at this; simpa using this
    -- `ℓ` carries `≡ 1` fixed points, so `Q ∈ ℓ`
    have hQℓ : pl.inc Q ℓ := by
      have := hline ℓ hℓf
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < cnt σ ℓ by omega)
      simp only [Finset.mem_filter, mem_fixedPts] at hx
      exact hptsQ x hx.1 ▸ hx.2
    exact ⟨Q, ℓ, hQℓ, hQf, hℓf, fun x hx => hptsQ x hx ▸ hQℓ,
      fun m hm => hlinesℓ m hm ▸ hQℓ⟩

/-- **Proposition `o3:types`** (Lemma `coll`, `p = 3`).  Let `σ ≠ 1` be a collineation with
`σ³ = 1` of a plane of order `18`, with Bruck's theorem (`hBruck`) and Hughes' parity
(`hodd`: `|Fix(σ)|` odd, Lemma `par9` for `e = 1`) as hypotheses.  Then either `Fix(σ)` is a
subplane of order `3`, or there is a flag `(Q, ℓ)` with all fixed points on `ℓ`, all fixed lines
through `Q`, and `|Fix(σ)| ∈ {1, 7, 13, 19}`. -/
theorem classification (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (σ : Collineation pl) (hσ : σ.toP ^ 3 = 1) (hne : σ.toP ≠ 1)
    (hodd : Odd σ.fixedPts.card) :
    pl.IsSubplane σ.fixedPts 3 ∨
      ∃ (Q : P) (ℓ : L), pl.inc Q ℓ ∧ σ.toP Q = Q ∧ σ.toL ℓ = ℓ ∧
        (∀ x, σ.toP x = x → pl.inc x ℓ) ∧ (∀ m, σ.toL m = m → pl.inc Q m) ∧
        σ.fixedPts.card ∈ ({1, 7, 13, 19} : Finset ℕ) := by
  by_cases hnq : NoFixedQuad σ
  · right
    obtain ⟨Q, ℓ, hQℓ, hQ, hℓ, hpts, hlines⟩ := exists_flag pl σ hσ hnq
    refine ⟨Q, ℓ, hQℓ, hQ, hℓ, hpts, hlines, ?_⟩
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hmodf := σ.card_fixedPts_modEq 3 hσ
    rw [pl.card_points] at hmodf
    unfold Nat.ModEq at hmodf
    have hle : σ.fixedPts.card ≤ 19 := by
      have : σ.fixedPts = σ.fixedPts.filter fun x => pl.inc x ℓ := by
        ext x; simp only [Finset.mem_filter, mem_fixedPts]
        exact ⟨fun h => ⟨h, hpts x h⟩, fun h => h.1⟩
      rw [this]; exact cnt_le σ ℓ
    obtain ⟨j, hj⟩ := hodd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · left
    unfold NoFixedQuad at hnq
    push Not at hnq
    obtain ⟨A, B, C, D, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD, h1, h2, h3, h4⟩ := hnq
    exact isSubplane_of_quad pl hBruck σ hσ hne hA hB hC hD hAB hAC hAD hBC hBD hCD h1 h2 h3 h4

/-- In the flag case with `19` fixed points (type E), `σ` fixes every point of `ℓ` and every line
through `Q`. -/
theorem elation_of_nineteen (pl : ProjectivePlane P L 18) (σ : Collineation pl) {Q : P} {ℓ : L}
    (hpts : ∀ x, σ.toP x = x → pl.inc x ℓ) (hlines : ∀ m, σ.toL m = m → pl.inc Q m)
    (h19 : σ.fixedPts.card = 19) :
    (∀ x, pl.inc x ℓ → σ.toP x = x) ∧ (∀ m, pl.inc Q m → σ.toL m = m) := by
  have hfl := σ.card_fixedPts_eq_card_fixedLines (by norm_num)
  constructor
  · have e : σ.fixedPts = univ.filter fun x => pl.inc x ℓ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simpa using hpts x (mem_fixedPts.mp hx)
      · rw [pl.card_on_line, h19]
    intro x hx
    have : x ∈ σ.fixedPts := e ▸ (by simpa using hx)
    exact mem_fixedPts.mp this
  · have e : σ.fixedLines = univ.filter fun m => pl.inc Q m := by
      apply Finset.eq_of_subset_of_card_le
      · intro m hm; simpa using hlines m (mem_fixedLines.mp hm)
      · rw [pl.card_through, ← hfl, h19]
    intro m hm
    have : m ∈ σ.fixedLines := e ▸ (by simpa using hm)
    exact mem_fixedLines.mp this

end Order3

end Plane18
