import Plane18.Partial.Order5.C15

/-!
# Order-5 collineations: steps (ii), (iii) of Lemma `c15Eblk` (the elation `t`)

Paper `plane18-collineation-groups/paper/main.tex`, Lemma `c15Eblk`. In `C15.lean` the
geometric input `1 ≤ δ(ℰ, tℰ) ≤ 4` was a hypothesis. Here it is derived from a light model of
the action of `σ` and the elation `t` on the non-fixed points of the lines of `π₀`, which keeps
the `ℤ₅`-phases forgotten by the words `f` (Remark `rem:Frelax`).

**Model** (`Elation Λ`, `Λ` = the lines of `π₀`). The `15` non-fixed points of a line `L ∈ Λ` are
`Pt = ℤ₅ × Fin 3` (phase, label), `σ` acts by `sh 1` (`sh k (a, s) = (a + k, s)`). The elation
`t` acts on `Λ` by `τ` (`τ³ = 1`) and maps the non-fixed points of `L` to those of `τ L` by
`T L`, commuting with `σ` (`T_sh`), with `t³ = 1` (`T3`); `t` fixes its axis `ℓ` pointwise
(`τℓ`, `Tℓ`) and no non-fixed point of another `τ`-fixed line (`fpf`: these are the lines
through the centre `Q`; a fixed point there would be off the axis).

A pair `ℰ, tℰ` of orbits of exterior lines (`Pair t`) is given by `e ∩ L = p L` and
`te ∩ L = q L`, with `q (τ L) = T L (p L)` (`hq`: `te ∩ τL = t(e ∩ L)`) and `meet`: for each
`k`, the lines `e` and `σᵏ te` are distinct (`tℰ ≠ ℰ`), so they share at most one point, and
points on different lines of `π₀` are different. The words are the labels: `f_ℰ(L) = (p L).2`,
`f_{tℰ}(L) = (q L).2`.

* `Pair.agree_bounds` (steps (ii), (iii)): with `A = {L : f_ℰ(L) = f_{tℰ}(L)}`, `ℓ ∈ A`, no other
  `τ`-fixed line is in `A`, a `τ`-cycle contains at most one line of `A` (two agreements force
  three, and three give phase differences `k₀, k₁, k₂` that are distinct, non-zero (as
  `k_ℓ = 0`) and sum to `0` in `ℤ₅`, impossible by `zmod5_three`), so
  `1 ≤ |A|` and `3 (|A| - 1) ≤ #{L : τ L ≠ L}`.
* `Pair.agree_le_four`: `|Λ| = 13` and at least `4` fixed lines give `1 ≤ a(ℰ, tℰ) ≤ 4`.
* `O5Data.delta_t_col`, `O5Data.delta_t_row`: `1 ≤ δ(ℰ, tℰ) ≤ 4` and `1 ≤ δ*(𝒳, t𝒳) ≤ 4` (dual
  model on `P0`: the lines through a fixed point, `t` fixing the lines through `Q` and the
  points of `ℓ`); `O5Data.c15Eblk_col_t`, `O5Data.c15Eblk_row_t`: Lemma `c15Eblk` with the
  model in place of the hypothesis on `δ`.

Not derived here: the model itself from a projective plane of order `18` with `σ` and `t`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5
namespace C15E

/-- A non-fixed point of a line of `π₀`: (phase in `ℤ₅`, label). -/
abbrev Pt := ZMod 5 × Fin 3

/-- `σᵏ` on the non-fixed points of a line of `π₀`. -/
def sh (k : ZMod 5) (x : Pt) : Pt := (x.1 + k, x.2)

lemma sh_sh (j k : ZMod 5) (x : Pt) : sh j (sh k x) = sh (k + j) x := by
  simp [sh, add_assoc]

lemma sh_zero (x : Pt) : sh 0 x = x := by simp [sh]

lemma sh_eq_self (k : ZMod 5) (x : Pt) (h : sh k x = x) : k = 0 := by
  have := congrArg Prod.fst h
  simpa [sh] using this

lemma label_eq (x y : Pt) (h : x.2 = y.2) : ∃ k, x = sh k y :=
  ⟨x.1 - y.1, by ext <;> simp [sh, h]⟩

lemma sh_inj (k : ZMod 5) {x y : Pt} (h : sh k x = sh k y) : x = y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [sh, add_left_inj] at h1 h2
  exact Prod.ext h1 h2

/-- The elation `t` on the non-fixed points of the lines of `π₀` (see the module doc). -/
structure Elation (Λ : Type*) where
  τ : Equiv.Perm Λ
  T : Λ → Pt → Pt
  T_sh : ∀ L k x, T L (sh k x) = sh k (T L x)
  τ3 : ∀ L, τ (τ (τ L)) = L
  T3 : ∀ L x, T (τ (τ L)) (T (τ L) (T L x)) = x
  ℓ : Λ
  τℓ : τ ℓ = ℓ
  Tℓ : ∀ x, T ℓ x = x
  fpf : ∀ L, L ≠ ℓ → τ L = L → ∀ x, T L x ≠ x

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- An exterior line `e` and its image `te` (up to `σ`), by their points on the lines of `π₀`. -/
structure Pair (t : Elation Λ) where
  p : Λ → Pt
  q : Λ → Pt
  hq : ∀ L, q (t.τ L) = t.T L (p L)
  meet : ∀ k L L', p L = sh k (q L) → p L' = sh k (q L') → L = L'

namespace Pair

variable {t : Elation Λ} (P : Pair t)

/-- The coordinates where the words `f_ℰ` and `f_{tℰ}` agree. -/
def A : Finset Λ := univ.filter fun L => (P.q L).2 = (P.p L).2

lemma mem_A {L : Λ} : L ∈ P.A ↔ (P.q L).2 = (P.p L).2 := by simp [A]

lemma q_ℓ : P.q t.ℓ = P.p t.ℓ := by
  have := P.hq t.ℓ
  rwa [t.τℓ, t.Tℓ] at this

/-- `ℓ ∈ A`: `te ∩ ℓ = t(e ∩ ℓ) = e ∩ ℓ`. -/
lemma ℓ_mem_A : t.ℓ ∈ P.A := by rw [mem_A, P.q_ℓ]

/-- `k_ℓ = 0`: if `e ∩ L = σᵏ(te ∩ L)` with `k = 0`, then `L = ℓ`. -/
lemma eq_ℓ_of_zero {L : Λ} (h : P.p L = sh 0 (P.q L)) : L = t.ℓ :=
  P.meet 0 L t.ℓ h (by rw [P.q_ℓ, sh_zero])

/-- Step (ii): a `τ`-fixed line other than `ℓ` (a line through `Q`) is not in `A`. -/
lemma not_mem_A_of_fixed {L : Λ} (hL : L ≠ t.ℓ) (hτ : t.τ L = L) : L ∉ P.A := by
  intro hA
  rw [mem_A] at hA
  have hqL : P.q L = t.T L (P.p L) := by rw [← P.hq L, hτ]
  obtain ⟨k, hk⟩ := label_eq _ _ hA
  rw [hqL] at hk
  have h3 := t.T3 L (P.p L)
  rw [hτ, hτ] at h3
  simp only [hk, t.T_sh, sh_sh] at h3
  have hk3 := sh_eq_self _ _ h3
  have h5 : ∀ k : ZMod 5, 3 * k = 0 → k = 0 := by decide
  have hk0 : k = 0 := h5 k (by linear_combination hk3)
  rw [hk0, sh_zero] at hk
  exact t.fpf L hL hτ _ hk

lemma τ_ne_ℓ {L : Λ} (hm : t.τ L ≠ L) : L ≠ t.ℓ := by
  rintro rfl; exact hm t.τℓ

lemma moved_τ {L : Λ} (hm : t.τ L ≠ L) : t.τ (t.τ L) ≠ t.τ L :=
  fun h => hm (t.τ.injective h)

/-- Step (iii): on a `τ`-cycle `L, τL, τ²L`, the lines `τL` and `τ²L` are not both in `A`.
(Two agreements force the third; the phase differences `k₀, k₁, k₂` then sum to `0`, are
pairwise distinct and non-zero, which is impossible in `ℤ₅`.) -/
lemma not_two (L : Λ) (hm : t.τ L ≠ L) : ¬ (t.τ L ∈ P.A ∧ t.τ (t.τ L) ∈ P.A) := by
  rintro ⟨h1, h2⟩
  rw [mem_A] at h1 h2
  obtain ⟨k1, hk1⟩ := label_eq _ _ h1.symm
  obtain ⟨k2, hk2⟩ := label_eq _ _ h2.symm
  -- the third agreement
  have hq0 : P.q L = sh (k1 + k2) (P.p L) := by
    have e0 : P.q L = t.T (t.τ (t.τ L)) (P.p (t.τ (t.τ L))) := by
      rw [← P.hq, t.τ3]
    have e2 : P.q (t.τ (t.τ L)) = t.T (t.τ L) (P.p (t.τ L)) := P.hq _
    have e1 : P.q (t.τ L) = t.T L (P.p L) := P.hq _
    rw [e0, hk2, e2, hk1, e1, t.T_sh, t.T_sh, t.T_sh, t.T3, sh_sh]
  have hk0 : P.p L = sh (-(k1 + k2)) (P.q L) := by
    rw [hq0, sh_sh]; simp [sh_zero]
  have hL0 : L ≠ t.ℓ := τ_ne_ℓ hm
  have hL1 : t.τ L ≠ t.ℓ := τ_ne_ℓ (moved_τ hm)
  have hL2 : t.τ (t.τ L) ≠ t.ℓ := τ_ne_ℓ (moved_τ (moved_τ hm))
  have h01 : t.τ L ≠ L := hm
  have h12 : t.τ (t.τ L) ≠ t.τ L := moved_τ hm
  have h02 : t.τ (t.τ L) ≠ L := by
    intro h
    have : t.τ (t.τ (t.τ L)) = t.τ L := by rw [h]
    rw [t.τ3] at this
    exact hm this.symm
  have n0 : -(k1 + k2) ≠ 0 := fun h => hL0 (P.eq_ℓ_of_zero (by rw [← h]; exact hk0))
  have n1 : k1 ≠ 0 := fun h => hL1 (P.eq_ℓ_of_zero (by rw [← h]; exact hk1))
  have n2 : k2 ≠ 0 := fun h => hL2 (P.eq_ℓ_of_zero (by rw [← h]; exact hk2))
  have d01 : -(k1 + k2) ≠ k1 := fun h => h01 (P.meet k1 _ _ hk1 (by rw [← h]; exact hk0))
  have d02 : -(k1 + k2) ≠ k2 := fun h => h02 (P.meet k2 _ _ hk2 (by rw [← h]; exact hk0))
  have d12 : k1 ≠ k2 := fun h => h12 (P.meet k2 _ _ hk2 (by rw [← h]; exact hk1))
  rcases C15.zmod5_three _ _ _ d01 d12 d02 (by ring) with h | h | h
  · exact n0 h
  · exact n1 h
  · exact n2 h

/-- On a `τ`-cycle at most one line lies in `A`. -/
lemma cycle_le_one (L : Λ) (hm : t.τ L ≠ L) :
    (if L ∈ P.A then 1 else 0) + (if t.τ L ∈ P.A then 1 else 0) +
      (if t.τ (t.τ L) ∈ P.A then 1 else 0) ≤ 1 := by
  have a := P.not_two L hm
  have b := P.not_two (t.τ L) (moved_τ hm)
  have c := P.not_two (t.τ (t.τ L)) (moved_τ (moved_τ hm))
  rw [t.τ3] at b c
  split_ifs <;> simp_all

/-- The moved lines (the `9` lines on the three `τ`-cycles). -/
def M (t : Elation Λ) : Finset Λ := univ.filter fun L => t.τ L ≠ L

lemma sum_comp_τ (F : Λ → ℕ) :
    ∑ L ∈ M t, F (t.τ L) = ∑ L ∈ M t, F L := by
  have hM : ∀ L, (t.τ L ∈ M t ↔ L ∈ M t) := by
    intro L
    simp only [M, mem_filter, mem_univ, true_and]
    exact ⟨fun h h' => h (congrArg t.τ h'), fun h => moved_τ h⟩
  unfold M
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp t.τ (fun L => if t.τ L ≠ L then F L else 0)]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases h : t.τ L = L <;> simp [h]

/-- `3 |A ∩ M| ≤ |M|`. -/
lemma three_mul_le : 3 * (P.A ∩ M t).card ≤ (M t).card := by
  have hS : (P.A ∩ M t).card = ∑ L ∈ M t, (if L ∈ P.A then 1 else 0) := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext L
    simp [and_comm]
  have h1 := sum_comp_τ (t := t) (fun L => if L ∈ P.A then 1 else 0)
  have h2 := sum_comp_τ (t := t) (fun L => if t.τ L ∈ P.A then 1 else 0)
  have hle : ∑ L ∈ M t, ((if L ∈ P.A then 1 else 0) + (if t.τ L ∈ P.A then 1 else 0) +
      (if t.τ (t.τ L) ∈ P.A then 1 else 0)) ≤ ∑ L ∈ M t, 1 :=
    Finset.sum_le_sum fun L hL => P.cycle_le_one L (by simpa [M] using hL)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h1, ← hS] at hle
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

/-- Steps (ii), (iii) of Lemma `c15Eblk`: `ℓ ∈ A` and `3 (|A| - 1) ≤ #{L : τ L ≠ L}`. -/
theorem agree_bounds : 1 ≤ P.A.card ∧ 3 * (P.A.card - 1) ≤ (M t).card := by
  refine ⟨Finset.card_pos.2 ⟨_, P.ℓ_mem_A⟩, ?_⟩
  have hsub : P.A ⊆ insert t.ℓ (P.A ∩ M t) := by
    intro L hL
    by_cases h : L = t.ℓ
    · simp [h]
    · refine mem_insert_of_mem (mem_inter.2 ⟨hL, ?_⟩)
      simp only [M, mem_filter, mem_univ, true_and]
      exact fun hτ => P.not_mem_A_of_fixed h hτ hL
  have := (card_le_card hsub).trans (card_insert_le _ _)
  have := P.three_mul_le
  omega

/-- With `13` lines and at least `4` of them `τ`-fixed: `1 ≤ a(ℰ, tℰ) ≤ 4`. -/
theorem agree_le_four (h13 : Fintype.card Λ = 13)
    (hfix : 4 ≤ (univ.filter fun L => t.τ L = L).card) :
    1 ≤ P.A.card ∧ P.A.card ≤ 4 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset Λ)) (fun L => t.τ L = L)
  rw [card_univ, h13] at hsplit
  have hM : (M t).card = (univ.filter fun L => ¬ t.τ L = L).card := rfl
  have := P.agree_bounds
  omega

end Pair

end C15E

/-! ### For the data of `W28.lean` -/

namespace O5Data

open C15 C15E

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq P0] [DecidableEq L0] [DecidableEq E] [DecidableEq X]

lemma agree_eq_card {Λ W : Type*} [Fintype Λ] [DecidableEq Λ] {t : Elation Λ} (P : Pair t)
    (f : W → Λ → Fin 3) (w w' : W) (hf : ∀ L, f w L = (P.p L).2)
    (hf' : ∀ L, f w' L = (P.q L).2) : agree f w w' = P.A.card := by
  simp only [agree, Pair.A, hf, hf', eq_comm]

/-- Steps (ii), (iii) of Lemma `c15Eblk`, columns: if the words of `ℰ` and `tℰ` are the labels
of a `Pair` for an elation whose `τ` fixes the `4` lines of `π₀` through a point `Q`, then
`1 ≤ δ(ℰ, tℰ) ≤ 4`. -/
theorem delta_t_col (D : O5Data P0 L0 E X) {e e' : E} (hne : e ≠ e') (t : Elation L0)
    (P : Pair t) (hf : ∀ L, D.f e L = (P.p L).2) (hf' : ∀ L, D.f e' L = (P.q L).2) (Q : P0)
    (hQ : ∀ L, D.pi0.inc Q L → t.τ L = L) :
    1 ≤ ∑ x, D.B x e * D.B x e' ∧ ∑ x, D.B x e * D.B x e' ≤ 4 := by
  classical
  have h13 : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  have hfix : 4 ≤ (univ.filter fun L => t.τ L = L).card := by
    have h4 := D.pi0.card_through Q
    calc 4 = (univ.filter fun L => D.pi0.inc Q L).card := by rw [h4]
      _ ≤ _ := card_le_card fun L hL => by
        simp only [mem_filter, mem_univ, true_and] at hL ⊢; exact hQ L hL
  have ha := P.agree_le_four h13 hfix
  have hF2 := D.F2 e e' hne
  rw [agree_eq_card P D.f e e' hf hf'] at hF2
  omega

/-- Steps (ii), (iii) of Lemma `c15Eblk`, rows (the dual model on the fixed points: `τ`
permutes `P0`, fixing the `4` points of a line `ℓ'` of `π₀`, and a `Pair` records the lines
through each fixed point): `1 ≤ δ*(𝒳, t𝒳) ≤ 4`. -/
theorem delta_t_row (D : O5Data P0 L0 E X) {x x' : X} (hne : x ≠ x') (t : Elation P0)
    (P : Pair t) (hg : ∀ Y, D.g x Y = (P.p Y).2) (hg' : ∀ Y, D.g x' Y = (P.q Y).2) (ℓ' : L0)
    (hℓ : ∀ Y, D.pi0.inc Y ℓ' → t.τ Y = Y) :
    1 ≤ ∑ e, D.B x e * D.B x' e ∧ ∑ e, D.B x e * D.B x' e ≤ 4 := by
  classical
  have h13 : Fintype.card P0 = 13 := D.card_P0
  have hfix : 4 ≤ (univ.filter fun Y => t.τ Y = Y).card := by
    have h4 := D.pi0.card_on_line ℓ'
    calc 4 = (univ.filter fun Y => D.pi0.inc Y ℓ').card := by rw [h4]
      _ ≤ _ := card_le_card fun Y hY => by
        simp only [mem_filter, mem_univ, true_and] at hY ⊢; exact hℓ Y hY
  have ha := P.agree_le_four h13 hfix
  have hF2 := D.F2_dual x x' hne
  rw [agree_eq_card P D.g x x' hg hg'] at hF2
  simp only at hF2
  omega

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Lemma `c15Eblk`, block column `j`, with steps (ii), (iii) derived from the model of `t`. -/
theorem c15Eblk_col_t (D : O5Data P0 L0 E X) (eX : X ≃ I × ZMod 3) (eE : E ≃ J × ZMod 3)
    (c : I → J → ZMod 3 → ℕ) (hB : ∀ x e, D.B x e = Bblk c (eX x) (eE e)) (j : J)
    (t : Elation L0) (P : Pair t) (hf : ∀ L, D.f (eE.symm (j, 0)) L = (P.p L).2)
    (hf' : ∀ L, D.f (eE.symm (j, 1)) L = (P.q L).2) (Q : P0)
    (hQ : ∀ L, D.pi0.inc Q L → t.τ L = L) :
    (∑ x, D.B x (eE.symm (j, 0)) * D.B x (eE.symm (j, 1)) = 1 ∨
        ∑ x, D.B x (eE.symm (j, 0)) * D.B x (eE.symm (j, 1)) = 2 ∨
        ∑ x, D.B x (eE.symm (j, 0)) * D.B x (eE.symm (j, 1)) = 4) ∧
      (∀ i, n2 (c i j) + n1 (c i j) ≤ 2) ∧ Dist (fun i => c i j) := by
  have hne : eE.symm (j, 0) ≠ eE.symm (j, 1) := by
    intro h
    have := congrArg Prod.snd (eE.symm.injective h)
    simp only at this
    exact absurd this (by decide)
  exact D.c15Eblk_col eX eE c hB j (D.delta_t_col hne t P hf hf' Q hQ)

/-- Lemma `c15Eblk`, block row `i`, with steps (ii), (iii) derived from the dual model. -/
theorem c15Eblk_row_t (D : O5Data P0 L0 E X) (eX : X ≃ I × ZMod 3) (eE : E ≃ J × ZMod 3)
    (c : I → J → ZMod 3 → ℕ) (hB : ∀ x e, D.B x e = Bblk c (eX x) (eE e)) (i : I)
    (t : Elation P0) (P : Pair t) (hg : ∀ Y, D.g (eX.symm (i, 0)) Y = (P.p Y).2)
    (hg' : ∀ Y, D.g (eX.symm (i, 1)) Y = (P.q Y).2) (ℓ' : L0)
    (hℓ : ∀ Y, D.pi0.inc Y ℓ' → t.τ Y = Y) :
    (∑ e, D.B (eX.symm (i, 0)) e * D.B (eX.symm (i, 1)) e = 1 ∨
        ∑ e, D.B (eX.symm (i, 0)) e * D.B (eX.symm (i, 1)) e = 2 ∨
        ∑ e, D.B (eX.symm (i, 0)) e * D.B (eX.symm (i, 1)) e = 4) ∧
      (∀ j, n2 (cT c j i) + n1 (cT c j i) ≤ 2) ∧ Dist (fun j => cT c j i) := by
  have hne : eX.symm (i, 0) ≠ eX.symm (i, 1) := by
    intro h
    have := congrArg Prod.snd (eX.symm.injective h)
    simp only at this
    exact absurd this (by decide)
  exact D.c15Eblk_row eX eE c hB i (D.delta_t_row hne t P hg hg' ℓ' hℓ)

end O5Data

end Order5
end Plane18
