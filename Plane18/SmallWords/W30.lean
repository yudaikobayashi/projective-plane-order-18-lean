import Plane18.SmallWords.Ternary

/-!
# Proposition `w30-32` of `small-words.tex`

For `n = 18`, a word of `C₃^⊥` of weight `30`, `31` or `32` (with `a ≥ b` entries `+1`, `-1`)
has `(a, b) = (15,15)`, `(17,14)`, `(19,13)` or `(16,16)`.

The case `(18, 12)` with a line of type `(0, 12)` ends with **Tarry's theorem** (there is no pair
of orthogonal Latin squares of order `6`).  It is *not* proved here: it enters as the hypothesis
`tarry : TarryStatement` of the main theorems (no axiom is added).

* `TarryStatement`: Tarry's theorem, stated for squares on `Fin 6`.
* `w30_32`: combinatorial form (`IsTernaryDual`).
* `word_weight_30_32`: the same for `w : P → ZMod 3` in `C₃^⊥`.
-/

open Finset
open scoped Classical

namespace Plane18

/-! ### Tarry's theorem (as a hypothesis) -/

/-- A Latin square of order `6` with rows, columns and symbols `Fin 6`. -/
def IsLatinSquare6 (S : Fin 6 → Fin 6 → Fin 6) : Prop :=
  (∀ i, Function.Injective (S i)) ∧ ∀ j, Function.Injective fun i => S i j

/-- Two squares are orthogonal if `(i, j) ↦ (S i j, T i j)` is injective. -/
def AreOrthogonal6 (S T : Fin 6 → Fin 6 → Fin 6) : Prop :=
  Function.Injective fun p : Fin 6 × Fin 6 => (S p.1 p.2, T p.1 p.2)

/-- **Tarry's theorem** (1900): there is no pair of orthogonal Latin squares of order `6`.
Not proved in this project; used only as an explicit hypothesis. -/
def TarryStatement : Prop :=
  ∀ S T : Fin 6 → Fin 6 → Fin 6, IsLatinSquare6 S → IsLatinSquare6 T → ¬ AreOrthogonal6 S T

/-- Tarry's theorem for squares indexed by arbitrary types (rows, columns of size `6`,
symbols at most `6`). -/
theorem TarryStatement.no_orthogonal {X Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype W] (tarry : TarryStatement) (hX : Fintype.card X = 6) (hY : Fintype.card Y = 6)
    (hZ : Fintype.card Z ≤ 6) (hW : Fintype.card W ≤ 6) (f : X → Y → Z) (g : X → Y → W)
    (hf1 : ∀ x, Function.Injective (f x)) (hf2 : ∀ y, Function.Injective fun x => f x y)
    (hg1 : ∀ x, Function.Injective (g x)) (hg2 : ∀ y, Function.Injective fun x => g x y)
    (ho : Function.Injective fun p : X × Y => (f p.1 p.2, g p.1 p.2)) : False := by
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hZ6 : Fintype.card Z = 6 :=
    le_antisymm hZ (hY ▸ Fintype.card_le_of_injective _ (hf1 x0))
  have hW6 : Fintype.card W = 6 :=
    le_antisymm hW (hY ▸ Fintype.card_le_of_injective _ (hg1 x0))
  let eX := Fintype.equivFinOfCardEq hX
  let eY := Fintype.equivFinOfCardEq hY
  let eZ := Fintype.equivFinOfCardEq hZ6
  let eW := Fintype.equivFinOfCardEq hW6
  refine tarry (fun i j => eZ (f (eX.symm i) (eY.symm j)))
    (fun i j => eW (g (eX.symm i) (eY.symm j))) ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
  · intro i j j' h; exact eY.symm.injective (hf1 _ (eZ.injective h))
  · intro j i i' h; exact eX.symm.injective (hf2 _ (eZ.injective h))
  · intro i j j' h; exact eY.symm.injective (hg1 _ (eW.injective h))
  · intro j i i' h; exact eX.symm.injective (hg2 _ (eW.injective h))
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [Prod.mk.injEq] at h
    have := @ho (eX.symm i, eY.symm j) (eX.symm i', eY.symm j')
      (by simp only [Prod.mk.injEq]; exact ⟨eZ.injective h.1, eW.injective h.2⟩)
    simp only [Prod.mk.injEq] at this
    rw [eX.symm.injective this.1, eY.symm.injective this.2]

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L]

section Generic

variable {n : ℕ} (pl : ProjectivePlane P L n)

lemma line_unique {x z : P} (hxz : x ≠ z) {k k' : L} (hx : pl.inc x k) (hz : pl.inc z k)
    (hx' : pl.inc x k') (hz' : pl.inc z k') : k = k' := by
  obtain ⟨ℓ, -, hu⟩ := pl.line_through x z hxz
  exact (hu k ⟨hx, hz⟩).trans (hu k' ⟨hx', hz'⟩).symm

lemma point_unique {k k' : L} (hk : k ≠ k') {y y' : P} (h1 : pl.inc y k) (h2 : pl.inc y k')
    (h3 : pl.inc y' k) (h4 : pl.inc y' k') : y = y' := by
  obtain ⟨z, -, hu⟩ := pl.point_on k k' hk
  exact (hu y ⟨h1, h2⟩).trans (hu y' ⟨h3, h4⟩).symm

/-- Two lines: `|B ∩ m| + |B ∩ ℓ| ≤ |B| + 1`. -/
lemma two_lines_le (B : Finset P) {m ℓ : L} (h : m ≠ ℓ) :
    pl.meet B m + pl.meet B ℓ ≤ B.card + 1 := by
  unfold meet
  have hu := Finset.card_union_add_card_inter (B.filter fun x => pl.inc x m)
    (B.filter fun x => pl.inc x ℓ)
  have h1 : (B.filter fun x => pl.inc x m) ∪ (B.filter fun x => pl.inc x ℓ) ⊆ B :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h2 : ((B.filter fun x => pl.inc x m) ∩ (B.filter fun x => pl.inc x ℓ)).card ≤ 1 := by
    rw [← Finset.filter_and]; exact pl.card_two_lines_le_one B h
  have := card_le_card h1
  omega

/-- Three lines: `|B ∩ m₁| + |B ∩ m₂| + |B ∩ m₃| ≤ |B| + 3`. -/
lemma three_lines_le (B : Finset P) {m₁ m₂ m₃ : L} (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃)
    (h23 : m₂ ≠ m₃) : pl.meet B m₁ + pl.meet B m₂ + pl.meet B m₃ ≤ B.card + 3 := by
  unfold meet
  set X₁ := B.filter fun x => pl.inc x m₁
  set X₂ := B.filter fun x => pl.inc x m₂
  set X₃ := B.filter fun x => pl.inc x m₃
  have i12 : (X₁ ∩ X₂).card ≤ 1 := by
    rw [← Finset.filter_and]; exact pl.card_two_lines_le_one B h12
  have i13 : (X₁ ∩ X₃).card ≤ 1 := by
    rw [← Finset.filter_and]; exact pl.card_two_lines_le_one B h13
  have i23 : (X₂ ∩ X₃).card ≤ 1 := by
    rw [← Finset.filter_and]; exact pl.card_two_lines_le_one B h23
  have u1 := Finset.card_union_add_card_inter X₁ X₂
  have u2 := Finset.card_union_add_card_inter (X₁ ∪ X₂) X₃
  rw [Finset.union_inter_distrib_right] at u2
  have u3 := Finset.card_union_le (X₁ ∩ X₃) (X₂ ∩ X₃)
  have hs : X₁ ∪ X₂ ∪ X₃ ⊆ B :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have := card_le_card hs
  omega

end Generic

section Eighteen

variable {pl : ProjectivePlane P L 18} {A B : Finset P}

/-- `|A| ≡ |B| (mod 3)` (the all-one vector lies in `C₃`). -/
lemma card_mod_three (hw : IsTernaryDual pl A B) : A.card % 3 = B.card % 3 := by
  have h1 := pl.sum_meet A
  have h2 := pl.sum_meet B
  have e : (∑ ℓ, pl.meet A ℓ) % 3 = (∑ ℓ, pl.meet B ℓ) % 3 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun ℓ _ => hw.2 ℓ, ← Finset.sum_nat_mod]
  rw [h1, h2] at e
  omega

/-! #### `a + 2b = 39` -/

/-- If `a + 2b = 39` and `B ≠ ∅`, then `a ≤ 19`. -/
lemma card_le_19_of_39 (hw : IsTernaryDual pl A B) (h39 : A.card + 2 * B.card = 39) {Q : P}
    (hQ : Q ∈ B) : A.card ≤ 19 := by
  have hQA : Q ∉ A := Finset.disjoint_right.mp hw.1 hQ
  have hpt : ∀ ℓ ∈ pl.pencil Q, pl.meet A ℓ ≤ 1 := by
    intro ℓ hℓ
    rw [pl.mem_pencil] at hℓ
    have hv := pl.one_le_meet hQ hℓ
    by_contra hu
    obtain ⟨x, hx, hxl⟩ := pl.exists_mem_of_one_le_meet (by omega : 1 ≤ pl.meet A ℓ)
    have h1 := eps_le_of_mem hw hx hxl
    simp only [eps] at h1
    omega
  have hs := Finset.sum_le_sum hpt
  rw [pl.sum_meet_pencil, if_neg hQA, Finset.sum_const, pl.card_pencil, smul_eq_mul] at hs
  omega

/-! #### `a + 2b = 42` -/

/-- `ψ(ℓ) = v(v-3)` on lines missing `A`, `0` otherwise. -/
noncomputable def psi (pl : ProjectivePlane P L 18) (A B : Finset P) (ℓ : L) : ℤ :=
  if pl.meet A ℓ = 0 then (pl.meet B ℓ : ℤ) * (pl.meet B ℓ - 3) else 0

section W42

variable (hw : IsTernaryDual pl A B) (h42 : A.card + 2 * B.card = 42)
include hw h42

lemma pencil_eps_42 {x : P} (hx : x ∈ A) : ∑ ℓ ∈ pl.pencil x, eps pl A B ℓ = 3 := by
  rw [pencil_eps hw hx]
  have : ((A.card + 2 * B.card : ℕ) : ℤ) = 42 := by exact_mod_cast h42
  push_cast at this; linarith

lemma u2v_le (ℓ : L) : pl.meet A ℓ = 0 ∨ pl.meet A ℓ + 2 * pl.meet B ℓ ≤ 6 := by
  by_cases hu : pl.meet A ℓ = 0
  · exact Or.inl hu
  · right
    obtain ⟨x, hx, hxl⟩ := pl.exists_mem_of_one_le_meet (by omega : 1 ≤ pl.meet A ℓ)
    have h1 := eps_le_of_mem hw hx hxl
    simp only [eps] at h1
    omega

lemma psi_line (ℓ : L) :
    (pl.meet B ℓ : ℤ) * eps pl B A ℓ - (pl.meet A ℓ : ℤ) * eps pl A B ℓ ≤ psi pl A B ℓ := by
  have hc := hw.2 ℓ
  have h6 := u2v_le hw h42 ℓ
  unfold psi eps
  by_cases hu : pl.meet A ℓ = 0
  · rw [if_pos hu, hu]; push_cast; ring_nf; exact le_refl _
  · rw [if_neg hu]
    have h6' : pl.meet A ℓ + 2 * pl.meet B ℓ ≤ 6 := by omega
    generalize pl.meet A ℓ = u at *
    generalize pl.meet B ℓ = v at *
    have : u ≤ 6 := by omega
    have : v ≤ 3 := by omega
    interval_cases u <;> interval_cases v <;> first | omega | norm_num

/-- `ψ`-sum lower bound from the two identities `(*)` of Lemma `excess`. -/
lemma psi_ge :
    (B.card : ℤ) * (B.card + 2 * A.card - 39) - 3 * A.card ≤ ∑ ℓ, psi pl A B ℓ := by
  have h1 := sum_u_eps hw
  have h2 := sum_u_eps hw.symm
  have e : (A.card : ℤ) + 2 * B.card - 39 = 3 := by
    have : ((A.card + 2 * B.card : ℕ) : ℤ) = 42 := by exact_mod_cast h42
    push_cast at this; linarith
  rw [e] at h1
  have hs := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ univ) => psi_line hw h42 ℓ
  rw [Finset.sum_sub_distrib, h1, h2] at hs
  linarith

omit h42 in
lemma sum_psi_big (hb : B.card ≤ 12) {m : L} (hm9 : 9 ≤ pl.meet B m) :
    ∑ ℓ, psi pl A B ℓ = psi pl A B m := by
  apply Finset.sum_eq_single m
  · intro ℓ _ hne
    unfold psi
    split_ifs with h
    · have := pl.two_lines_le B (Ne.symm hne)
      have hc := hw.2 ℓ
      rw [h] at hc
      have : pl.meet B ℓ = 0 ∨ pl.meet B ℓ = 3 := by omega
      rcases this with e | e <;> simp [e]
    · rfl
  · intro h; exact absurd (mem_univ m) h

omit h42 in
lemma sum_psi_small (hb : B.card ≤ 12) (h : ∀ m, pl.meet A m = 0 → pl.meet B m < 9) :
    ∑ ℓ, psi pl A B ℓ ≤ 36 := by
  have e : ∀ ℓ, psi pl A B ℓ = if pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6 then 18 else 0 := by
    intro ℓ
    unfold psi
    by_cases h0 : pl.meet A ℓ = 0
    · have hc := hw.2 ℓ
      have h9 := h ℓ h0
      rw [h0] at hc
      have : pl.meet B ℓ = 0 ∨ pl.meet B ℓ = 3 ∨ pl.meet B ℓ = 6 := by omega
      rcases this with e | e | e <;> simp [h0, e]
    · simp [h0]
  rw [Finset.sum_congr rfl fun ℓ _ => e ℓ, sum_ind]
  have hn : (univ.filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6).card ≤ 2 := by
    by_contra hc
    push_neg at hc
    obtain ⟨m₁, m₂, m₃, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hc
    simp only [mem_filter, mem_univ, true_and] at h1 h2 h3
    have := pl.three_lines_le B h12 h13 h23
    omega
  have : ((univ.filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6).card : ℤ) ≤ 2 := by
    exact_mod_cast hn
  linarith

end W42

/-! #### `(a, b) = (18, 12)` with a line of type `(0, 9)` -/

lemma no_0_9_of_18_12 (hw : IsTernaryDual pl A B) (ha : A.card = 18) (hb : B.card = 12) {m : L}
    (hm0 : pl.meet A m = 0) (hm9 : pl.meet B m = 9) : False := by
  have h42 : A.card + 2 * B.card = 42 := by omega
  set Y := B.filter fun Q => pl.inc Q m with hY
  set Bm := B.filter fun Q => ¬ pl.inc Q m with hBm
  have hYc : Y.card = 9 := hm9
  have hsplit := Finset.card_filter_add_card_filter_not (s := B) (p := fun Q => pl.inc Q m)
  rw [← hY, ← hBm, hYc, hb] at hsplit
  obtain ⟨R, hR⟩ : Bm.Nonempty := by rw [← Finset.card_pos]; omega
  have hRB : R ∈ B := (mem_filter.mp hR).1
  have hRm : ¬ pl.inc R m := (mem_filter.mp hR).2
  have hRY : R ∉ Y := fun h => hRm (mem_filter.mp h).2
  have hv : ∀ ℓ, pl.meet B ℓ = pl.meet Y ℓ + pl.meet Bm ℓ := by
    intro ℓ
    unfold meet
    rw [← Finset.card_filter_add_card_filter_not (s := B.filter fun z => pl.inc z ℓ)
      (p := fun z => pl.inc z m)]
    have e1 : Y.filter (fun z => pl.inc z ℓ)
        = (B.filter fun z => pl.inc z ℓ).filter fun z => pl.inc z m := by
      ext z; simp only [hY, mem_filter]; tauto
    have e2 : Bm.filter (fun z => pl.inc z ℓ)
        = (B.filter fun z => pl.inc z ℓ).filter fun z => ¬ pl.inc z m := by
      ext z; simp only [hBm, mem_filter]; tauto
    rw [e1, e2]
  have hpt : ∀ ℓ ∈ pl.pencil R,
      3 * (pl.meet Y ℓ : ℤ) ≤ eps pl B A ℓ + 3 * ((pl.meet Bm ℓ : ℤ) - 1) := by
    intro ℓ hℓ
    rw [pl.mem_pencil] at hℓ
    have hne : m ≠ ℓ := by rintro rfl; exact hRm hℓ
    have h1 : pl.meet Y ℓ ≤ 1 := pl.meet_filter_le_one B hne
    have h2 : 1 ≤ pl.meet Bm ℓ := pl.one_le_meet hR hℓ
    have h3 := eps_nonneg_of_mem hw.symm hRB hℓ
    have hc := hw.2 ℓ
    have h6 := u2v_le hw h42 ℓ
    have h4 := hv ℓ
    simp only [eps] at h3 ⊢
    omega
  have hs := Finset.sum_le_sum hpt
  have hYs := pl.pencil_sum_int Y R
  have hBs := pl.pencil_sum_int Bm R
  rw [if_neg hRY, hYc] at hYs
  rw [if_pos hR] at hBs
  have hε := pencil_eps hw.symm hRB
  rw [ha, hb] at hε
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    pl.card_pencil, nsmul_eq_mul, hYs, hBs, hε] at hs
  have : (Bm.card : ℤ) = 3 := by exact_mod_cast (by omega : Bm.card = 3)
  push_cast at hs
  linarith

/-! #### `(a, b) = (18, 12)` with a line of type `(0, 12)`: Tarry -/

lemma no_0_12_of_18_12 (tarry : TarryStatement) (hw : IsTernaryDual pl A B) (ha : A.card = 18)
    (hb : B.card = 12) {m : L} (hm0 : pl.meet A m = 0) (hm12 : pl.meet B m = 12) : False := by
  have hAm : ∀ x ∈ A, ¬ pl.inc x m := by
    intro x hx hxm
    have := pl.one_le_meet hx hxm
    omega
  have hBm : ∀ Q ∈ B, pl.inc Q m :=
    Finset.filter_card_eq (by rw [hb]; exact hm12)
  have hv1 : ∀ ℓ, ℓ ≠ m → pl.meet B ℓ ≤ 1 := by
    intro ℓ hne
    have := pl.meet_filter_le_one B (Ne.symm hne)
    rwa [Finset.filter_true_of_mem hBm] at this
  have hpA : ∀ x ∈ A, ∑ ℓ ∈ pl.pencil x, eps pl A B ℓ = 3 := by
    intro x hx; rw [pencil_eps hw hx, ha, hb]; norm_num
  have hpB : ∀ Q ∈ B, ∑ ℓ ∈ pl.pencil Q, eps pl B A ℓ = 9 := by
    intro Q hQ; rw [pencil_eps hw.symm hQ, ha, hb]; norm_num
  -- no line of type `(4,1)`
  have no41 : ∀ ℓ, ¬ (pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1) := by
    rintro ℓ ⟨h4, h1⟩
    obtain ⟨Q, hQ, hQl⟩ := pl.exists_mem_of_one_le_meet (by omega : 1 ≤ pl.meet B ℓ)
    have hne : ℓ ≠ m := by rintro rfl; omega
    have hsub : ({ℓ, m} : Finset L) ⊆ pl.pencil Q := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact (pl.mem_pencil).mpr hQl
      · exact (pl.mem_pencil).mpr (hBm Q hQ)
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => eps_nonneg_of_mem hw.symm hQ ((pl.mem_pencil).mp hk))
    rw [Finset.sum_pair hne, hpB Q hQ] at this
    simp only [eps, h4, h1, hm0, hm12] at this
    norm_num at this
  -- a line through a point of `A` with `ε₊ > 0` has type `(6,0)`
  have type60 : ∀ x ∈ A, ∀ ℓ, pl.inc x ℓ → 0 < eps pl A B ℓ →
      pl.meet A ℓ = 6 ∧ pl.meet B ℓ = 0 := by
    intro x hx ℓ hxl hpos
    have hle := eps_le_of_mem hw hx hxl
    have hne : ℓ ≠ m := by rintro rfl; exact hAm x hx hxl
    have := hv1 ℓ hne
    have hc := hw.2 ℓ
    have := no41 ℓ
    rw [ha, hb] at hle
    simp only [eps] at hle hpos
    omega
  -- through `x ∈ A`, the other lines than a `(6,0)`-line have `ε₊ = 0`
  have zero_other : ∀ x ∈ A, ∀ l k, pl.inc x l → pl.inc x k →
      pl.meet A l = 6 → pl.meet B l = 0 → k ≠ l → eps pl A B k = 0 := by
    intro x hx l k hxl hxk h6 h0 hne
    have hsub : ({k, l} : Finset L) ⊆ pl.pencil x := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (pl.mem_pencil).mpr hxk
      · exact (pl.mem_pencil).mpr hxl
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => eps_nonneg_of_mem hw hx ((pl.mem_pencil).mp hj))
    rw [Finset.sum_pair hne, hpA x hx] at this
    have hl : eps pl A B l = 3 := by simp [eps, h6, h0]
    have := eps_nonneg_of_mem hw hx hxk
    linarith
  have exists60 : ∀ x ∈ A, ∃ l, pl.inc x l ∧ pl.meet A l = 6 ∧ pl.meet B l = 0 := by
    intro x hx
    by_contra hcon
    have : ∀ ℓ ∈ pl.pencil x, eps pl A B ℓ ≤ 0 := by
      intro ℓ hℓ
      by_contra hpos
      have h := type60 x hx ℓ ((pl.mem_pencil).mp hℓ) (by linarith)
      exact hcon ⟨ℓ, (pl.mem_pencil).mp hℓ, h⟩
    have := Finset.sum_nonpos this
    rw [hpA x hx] at this
    norm_num at this
  -- two disjoint `(6,0)`-lines `l₁`, `l₂`
  obtain ⟨x₀, hx₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l₁, hx₀l₁, h1a, h1b⟩ := exists60 x₀ hx₀
  have hsp := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => pl.inc x l₁)
  have h1a' : (A.filter fun x => pl.inc x l₁).card = 6 := h1a
  obtain ⟨x₁, hx₁⟩ : (A.filter fun x => ¬ pl.inc x l₁).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨hx₁A, hx₁l₁⟩ := mem_filter.mp hx₁
  obtain ⟨l₂, hx₁l₂, h2a, h2b⟩ := exists60 x₁ hx₁A
  have hne12 : l₁ ≠ l₂ := by rintro rfl; exact hx₁l₁ hx₁l₂
  have hdisj : ∀ x ∈ A, pl.inc x l₁ → ¬ pl.inc x l₂ := by
    intro x hx h1 h2
    have := zero_other x hx l₁ l₂ h1 h2 h1a h1b (Ne.symm hne12)
    simp [eps, h2a, h2b] at this
  have hl1m : l₁ ≠ m := by rintro rfl; exact hAm x₀ hx₀ hx₀l₁
  -- the four index sets
  set G₁ := A.filter fun x => pl.inc x l₁ with hG₁
  set G₂ := A.filter fun x => pl.inc x l₂ with hG₂
  set S₃ := A.filter fun x => ¬ pl.inc x l₁ ∧ ¬ pl.inc x l₂ with hS₃
  set Zs := univ.filter fun Z => pl.inc Z m ∧ Z ∉ B ∧ ¬ pl.inc Z l₁ with hZs
  have hG₁c : G₁.card = 6 := h1a
  have hG₂c : G₂.card = 6 := h2a
  have hS₃c : S₃.card ≤ 6 := by
    have d1 : Disjoint G₁ G₂ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hdisj x (mem_filter.mp h1).1 (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have d2 : Disjoint (G₁ ∪ G₂) S₃ := by
      rw [Finset.disjoint_left]; intro x h1 h3
      simp only [hG₁, hG₂, hS₃, mem_union, mem_filter] at h1 h3
      tauto
    have hs : G₁ ∪ G₂ ∪ S₃ ⊆ A :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have := card_le_card hs
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at this
    omega
  have hZsc : Zs.card ≤ 6 := by
    obtain ⟨Z₀, ⟨hZ₀1, hZ₀m⟩, -⟩ := pl.point_on l₁ m hl1m
    have hZ₀B : Z₀ ∉ B := by
      intro h; have := pl.one_le_meet h hZ₀1; omega
    have hnot : Z₀ ∉ Zs ∪ B := by
      simp only [hZs, mem_union, mem_filter, mem_univ, true_and]; tauto
    have d : Disjoint Zs B := by
      rw [Finset.disjoint_left]; intro Z h1 h2
      exact (mem_filter.mp h1).2.2.1 h2
    have hs : insert Z₀ (Zs ∪ B) ⊆ univ.filter fun Z => pl.inc Z m := by
      intro Z hZ
      simp only [mem_insert, mem_union, hZs, mem_filter, mem_univ, true_and] at hZ ⊢
      rcases hZ with rfl | h | h
      · exact hZ₀m
      · exact h.1
      · exact hBm Z h
    have := card_le_card hs
    rw [card_insert_of_notMem hnot, card_union_of_disjoint d, pl.card_on_line, hb] at this
    omega
  -- the two squares
  have H : ∀ (x : G₁) (y : G₂), ∃ z : S₃, ∃ Z : Zs, ∃ k : L,
      pl.inc x.1 k ∧ pl.inc y.1 k ∧ pl.inc z.1 k ∧ pl.inc Z.1 k := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨hxA, hxl⟩ := mem_filter.mp hx
    obtain ⟨hyA, hyl⟩ := mem_filter.mp hy
    have hyl1 : ¬ pl.inc y l₁ := fun h => hdisj y hyA h hyl
    have hxl2 : ¬ pl.inc x l₂ := hdisj x hxA hxl
    have hxy : x ≠ y := by rintro rfl; exact hyl1 hxl
    obtain ⟨k, ⟨hxk, hyk⟩, -⟩ := pl.line_through x y hxy
    have hk1 : k ≠ l₁ := by rintro rfl; exact hyl1 hyk
    have hk2 : k ≠ l₂ := by rintro rfl; exact hxl2 hxk
    have hkm : k ≠ m := by rintro rfl; exact hAm x hxA hxk
    have heps := zero_other x hxA l₁ k hxl hxk h1a h1b hk1
    have htype := ((eps_values hw (pl.one_le_meet hxA hxk)).2.2.1).mp heps
    have hpair : ({x, y} : Finset P) ⊆ A.filter fun z => pl.inc z k := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hxA, hxk⟩
      · exact mem_filter.mpr ⟨hyA, hyk⟩
    have h2 := card_le_card hpair
    rw [card_pair hxy] at h2
    have hu : pl.meet A k = 3 ∧ pl.meet B k = 0 := by
      unfold meet at htype ⊢; omega
    -- the third point
    have hc3 : (((A.filter fun z => pl.inc z k).erase x).erase y).card = 1 := by
      rw [card_erase_of_mem, card_erase_of_mem (mem_filter.mpr ⟨hxA, hxk⟩)]
      · exact (show (A.filter fun z => pl.inc z k).card = 3 from hu.1) ▸ rfl
      · exact mem_erase.mpr ⟨Ne.symm hxy, mem_filter.mpr ⟨hyA, hyk⟩⟩
    obtain ⟨z, hz⟩ : (((A.filter fun z => pl.inc z k).erase x).erase y).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
    obtain ⟨hzx, hz''⟩ := mem_erase.mp hz'
    obtain ⟨hzA, hzk⟩ := mem_filter.mp hz''
    have hzl1 : ¬ pl.inc z l₁ := fun h => hk1 (pl.line_unique (Ne.symm hzx) hxk hzk hxl h)
    have hzl2 : ¬ pl.inc z l₂ := fun h => hk2 (pl.line_unique (Ne.symm hzy) hyk hzk hyl h)
    obtain ⟨Z, ⟨hZk, hZm⟩, -⟩ := pl.point_on k m hkm
    have hZB : Z ∉ B := by
      intro h; have := pl.one_le_meet h hZk; omega
    have hZx : x ≠ Z := by rintro rfl; exact hAm x hxA hZm
    have hZl1 : ¬ pl.inc Z l₁ := fun h => hk1 (pl.line_unique hZx hxk hZk hxl h)
    exact ⟨⟨z, mem_filter.mpr ⟨hzA, hzl1, hzl2⟩⟩,
      ⟨Z, mem_filter.mpr ⟨mem_univ _, hZm, hZB, hZl1⟩⟩, k, hxk, hyk, hzk, hZk⟩
  choose f g k hk using H
  -- basic facts
  have mG₁ : ∀ x : G₁, x.1 ∈ A ∧ pl.inc x.1 l₁ := fun x => mem_filter.mp x.2
  have mG₂ : ∀ y : G₂, y.1 ∈ A ∧ pl.inc y.1 l₂ := fun y => mem_filter.mp y.2
  have mS₃ : ∀ z : S₃, z.1 ∈ A ∧ ¬ pl.inc z.1 l₁ ∧ ¬ pl.inc z.1 l₂ := fun z => mem_filter.mp z.2
  have mZs : ∀ Z : Zs, pl.inc Z.1 m ∧ Z.1 ∉ B ∧ ¬ pl.inc Z.1 l₁ :=
    fun Z => (mem_filter.mp Z.2).2
  have kne1 : ∀ x y, k x y ≠ l₁ := by
    intro x y h
    have := (hk x y).2.1; rw [h] at this
    exact hdisj y.1 (mG₂ y).1 this (mG₂ y).2
  have kne2 : ∀ x y, k x y ≠ l₂ := by
    intro x y h
    have := (hk x y).1; rw [h] at this
    exact hdisj x.1 (mG₁ x).1 (mG₁ x).2 this
  -- row and column uniqueness from the two lines `l₁`, `l₂`
  have row : ∀ x y y', k x y = k x y' → y = y' := by
    intro x y y' e
    apply Subtype.ext
    have := (hk x y').2.1; rw [← e] at this
    exact pl.point_unique (kne2 x y) (hk x y).2.1 (mG₂ y).2 this (mG₂ y').2
  have col : ∀ x x' y, k x y = k x' y → x = x' := by
    intro x x' y e
    apply Subtype.ext
    have := (hk x' y).1; rw [← e] at this
    exact pl.point_unique (kne1 x y) (hk x y).1 (mG₁ x).2 this (mG₁ x').2
  have xz : ∀ (x : G₁) (z : S₃), x.1 ≠ z.1 := fun x z h => (mS₃ z).2.1 (h ▸ (mG₁ x).2)
  have yz : ∀ (y : G₂) (z : S₃), y.1 ≠ z.1 := fun y z h => (mS₃ z).2.2 (h ▸ (mG₂ y).2)
  have xZ : ∀ (x : G₁) (Z : Zs), x.1 ≠ Z.1 := fun x Z h => hAm x.1 (mG₁ x).1 (h ▸ (mZs Z).1)
  have yZ : ∀ (y : G₂) (Z : Zs), y.1 ≠ Z.1 := fun y Z h => hAm y.1 (mG₂ y).1 (h ▸ (mZs Z).1)
  have zZ : ∀ (z : S₃) (Z : Zs), z.1 ≠ Z.1 := fun z Z h => hAm z.1 (mS₃ z).1 (h ▸ (mZs Z).1)
  refine TarryStatement.no_orthogonal tarry (X := G₁) (Y := G₂) (Z := S₃) (W := Zs)
    (by rw [Fintype.card_coe]; exact hG₁c) (by rw [Fintype.card_coe]; exact hG₂c)
    (by rw [Fintype.card_coe]; exact hS₃c) (by rw [Fintype.card_coe]; exact hZsc) f g
    ?_ ?_ ?_ ?_ ?_
  · intro x y y' e
    have h' := (hk x y').2.2.1; rw [← e] at h'
    exact row x y y' (pl.line_unique (xz x (f x y)) (hk x y).1 (hk x y).2.2.1 (hk x y').1 h')
  · intro y x x' e
    have h' := (hk x' y).2.2.1; simp only at e; rw [← e] at h'
    exact col x x' y (pl.line_unique (yz y (f x y)) (hk x y).2.1 (hk x y).2.2.1 (hk x' y).2.1 h')
  · intro x y y' e
    have h' := (hk x y').2.2.2; rw [← e] at h'
    exact row x y y' (pl.line_unique (xZ x (g x y)) (hk x y).1 (hk x y).2.2.2 (hk x y').1 h')
  · intro y x x' e
    have h' := (hk x' y).2.2.2; simp only at e; rw [← e] at h'
    exact col x x' y (pl.line_unique (yZ y (g x y)) (hk x y).2.1 (hk x y).2.2.2 (hk x' y).2.1 h')
  · rintro ⟨x, y⟩ ⟨x', y'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have h1 := (hk x' y').2.2.1; rw [← e1] at h1
    have h2 := (hk x' y').2.2.2; rw [← e2] at h2
    have ek := pl.line_unique (zZ (f x y) (g x y)) (hk x y).2.2.1 (hk x y).2.2.2 h1 h2
    have hx : x = x' := Subtype.ext
      (pl.point_unique (kne1 x y) (hk x y).1 (mG₁ x).2 (ek ▸ (hk x' y').1) (mG₁ x').2)
    have hy : y = y' := Subtype.ext
      (pl.point_unique (kne2 x y) (hk x y).2.1 (mG₂ y).2 (ek ▸ (hk x' y').2.1) (mG₂ y').2)
    rw [hx, hy]

/-! #### Proposition `w30-32` -/

/-- The sign patterns allowed by Proposition `w30-32`. -/
def W3032 (a b : ℕ) : Prop :=
  (a = 15 ∧ b = 15) ∨ (a = 17 ∧ b = 14) ∨ (a = 19 ∧ b = 13) ∨ (a = 16 ∧ b = 16)

/-- **Proposition `w30-32`** (combinatorial form), assuming Tarry's theorem. -/
theorem w30_32 (tarry : TarryStatement) (hw : IsTernaryDual pl A B)
    (hs1 : 30 ≤ A.card + B.card) (hs2 : A.card + B.card ≤ 32) (hab : B.card ≤ A.card) :
    W3032 A.card B.card := by
  have hmod := card_mod_three hw
  obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have h39 := le_of_mem hw hx
  obtain ⟨Q, hQ⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  have key : ∀ a b : ℕ, 30 ≤ a + b → a + b ≤ 32 → b ≤ a → a % 3 = b % 3 → 39 ≤ a + 2 * b →
      W3032 a b ∨ a + 2 * b = 39 ∨ (a = 20 ∧ b = 11) ∨ (a = 18 ∧ b = 12) ∨ (a = 22 ∧ b = 10) := by
    intro a b h1 h2 h3 h4 h5
    have hb : b ≤ 16 := by omega
    have ha : a ≤ 32 := by omega
    interval_cases b <;> interval_cases a <;> first | omega | simp [W3032]
  have := key _ _ hs1 hs2 hab hmod h39
  rcases this with h | h | h | h | h
  · exact h
  · have := card_le_19_of_39 hw h hQ
    omega
  all_goals
    exfalso
    have h42 : A.card + 2 * B.card = 42 := by omega
    have hge := psi_ge hw h42
    rw [h.1, h.2] at hge
    norm_num at hge
    by_cases hbig : ∃ m, pl.meet A m = 0 ∧ 9 ≤ pl.meet B m
    · obtain ⟨m, hm0, hm9⟩ := hbig
      rw [sum_psi_big hw (by omega) hm9] at hge
      have hc := hw.2 m
      have hle := pl.meet_le_card B m
      rw [hm0] at hc
      unfold psi at hge
      rw [if_pos hm0] at hge
      have : pl.meet B m = 9 ∨ (pl.meet B m = 12 ∧ A.card = 18 ∧ B.card = 12) := by omega
      rcases this with e | ⟨e, ha, hb⟩
      · first
          | exact no_0_9_of_18_12 hw h.1 h.2 hm0 e
          | (rw [e] at hge; norm_num at hge)
      · exact no_0_12_of_18_12 tarry hw ha hb hm0 e
    · push_neg at hbig
      have := sum_psi_small hw (by omega) hbig
      linarith

/-- **Proposition `w30-32`** for `w : P → ZMod 3` in `C₃^⊥` (up to `w ↦ -w`, which swaps the
counts of `1` and `2`), assuming Tarry's theorem. -/
theorem word_weight_30_32 (tarry : TarryStatement) (pl : ProjectivePlane P L 18)
    (w : P → ZMod 3) (hw : InDual3 pl w) (h1 : 30 ≤ weight3 w) (h2 : weight3 w ≤ 32) :
    W3032 (univ.filter fun x => w x = 1).card (univ.filter fun x => w x = 2).card ∨
    W3032 (univ.filter fun x => w x = 2).card (univ.filter fun x => w x = 1).card := by
  rw [inDual_iff] at hw
  rw [weight3_eq] at h1 h2
  rcases le_total (univ.filter fun x => w x = 2).card (univ.filter fun x => w x = 1).card with
    h | h
  · exact Or.inl (w30_32 tarry hw h1 h2 h)
  · exact Or.inr (w30_32 tarry hw.symm (by omega) (by omega) h)


end Eighteen

end ProjectivePlane

end Plane18
