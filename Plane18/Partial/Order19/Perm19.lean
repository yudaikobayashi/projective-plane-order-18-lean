import Plane18.Plane
import Plane18.Collineation
import Plane18.Partial.TDelta

/-!
# Order 19 as a problem on permutations (paper, Proposition `prop:perm19` (a))

Let `p = n + 1` and let `α` be a set of `n - 1` labels. For permutations `π : ZMod p → Perm α`
(only `π x`, `x ≠ 0`, matters) we build the incidence structure of the proof of
Proposition `prop:perm19`:

* points: `P` (`none`), the points `ℓ_c` of `ℓ` (`some (inl c)`) and the points `(c, k)`
  (`some (inr (c, k))`);
* lines: `ℓ` (`none`), the lines `m_c = P ℓ_c` (`some (inl c)`) and the lines `L_{j,t}`
  (`some (inr (j, t))`), consisting of `ℓ_t` and the points `(t + x, π_x j)`, `x ≠ 0`.

Main results.
* `lineThrough_iff`: any two distinct points lie on exactly one line if and only if, for every
  `δ ≠ 0`, the family `π_{x+δ} π_x⁻¹` (`x ≠ 0, -δ`) is sharply transitive (indexed form `STI`).
* `STI_iff_sharplyTransitive`: with `|α| + 2 = p`, the indexed form is equivalent to
  `TDelta.SharplyTransitive (TDelta.T π δ)` (the set form used in `TDelta.lean`).
* `plane`: with `|α| + 2 = p` and the condition, the structure is a projective plane of order
  `|α| + 1`; `sigma` is a collineation with `σ^p = 1` fixing the antiflag `(P, ℓ)`.
* `point_on_of_lineThrough`: the general counting step (two points on a unique line, constant
  line and point degrees `n + 1 ≥ 2` ⇒ two lines meet in a unique point).

The other direction of (a) (a plane of order `n` with a collineation of order `p = n + 1` fixing
an antiflag is isomorphic to such a structure) is the coordinatisation of the paper; here it is
taken in the form of the model: a plane on these points and lines with this incidence.
-/

open Equiv Finset
open scoped Classical

namespace Plane18.Order19

variable {p : ℕ} {α : Type*}

/-- Points: `P`, `ℓ_c`, `(c, k)`. -/
abbrev Pt (p : ℕ) (α : Type*) := Option (ZMod p ⊕ ZMod p × α)

/-- Lines: `ℓ`, `m_c`, `L_{j,t}`. -/
abbrev Ln (p : ℕ) (α : Type*) := Option (ZMod p ⊕ α × ZMod p)

/-- The incidence of the proof of Proposition `prop:perm19`. -/
def inc (π : ZMod p → Perm α) : Pt p α → Ln p α → Prop
  | none, none => False
  | none, some (.inl _) => True
  | none, some (.inr _) => False
  | some (.inl _), none => True
  | some (.inl c), some (.inl c') => c = c'
  | some (.inl c), some (.inr (_, t)) => c = t
  | some (.inr _), none => False
  | some (.inr (c, _)), some (.inl c') => c = c'
  | some (.inr (c, k)), some (.inr (j, t)) => c ≠ t ∧ π (c - t) j = k

/-- Indexed sharply transitive form of the condition on `T_δ`: for all `k, k'` exactly one
`x ∉ {0, -δ}` has `π_{x+δ} π_x⁻¹ k = k'`. -/
def STI (π : ZMod p → Perm α) (δ : ZMod p) : Prop :=
  ∀ k k' : α, ∃! x : ZMod p, x ≠ 0 ∧ x + δ ≠ 0 ∧ π (x + δ) ((π x).symm k) = k'

/-- Any two distinct points lie on exactly one line. -/
def LineThrough (π : ZMod p → Perm α) : Prop :=
  ∀ x y : Pt p α, x ≠ y → ∃! l : Ln p α, inc π x l ∧ inc π y l

section Lines

variable (π : ZMod p → Perm α)

/-- A line `l₀` through `x` and `y` that is the only one. -/
theorem uniq_of {x y : Pt p α} (l₀ : Ln p α) (h₀ : inc π x l₀ ∧ inc π y l₀)
    (h : ∀ l, inc π x l → inc π y l → l = l₀) : ∃! l : Ln p α, inc π x l ∧ inc π y l :=
  ⟨l₀, h₀, fun l hl => h l hl.1 hl.2⟩

/-- The case of two points `(a, k)`, `(b, k')` with `a ≠ b`: this is where `STI` is used. -/
theorem uniq_pt_pt (hST : ∀ δ : ZMod p, δ ≠ 0 → STI π δ) {a b : ZMod p} (hab : a ≠ b)
    (k k' : α) :
    ∃! l : Ln p α, inc π (some (.inr (a, k))) l ∧ inc π (some (.inr (b, k'))) l := by
  have hδ : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨x, ⟨hx0, hxδ, hxk⟩, hxu⟩ := hST (b - a) hδ k k'
  refine uniq_of π (some (.inr ((π x).symm k, a - x))) ⟨?_, ?_⟩ ?_
  · refine ⟨fun h => hx0 (sub_eq_self.mp h.symm), ?_⟩
    simp
  · refine ⟨?_, ?_⟩
    · intro h
      apply hxδ
      rw [h]; ring
    · have : b - (a - x) = x + (b - a) := by ring
      rw [this]; exact hxk
  · rintro (_ | c | ⟨j, t⟩) h1 h2
    · exact h1.elim
    · exact absurd ((h1 : a = c).trans (h2 : b = c).symm) hab
    · obtain ⟨hat, hj⟩ := (h1 : a ≠ t ∧ π (a - t) j = k)
      obtain ⟨hbt, hj'⟩ := (h2 : b ≠ t ∧ π (b - t) j = k')
      have hx' : a - t = x := by
        refine hxu (a - t) ⟨sub_ne_zero.mpr hat, ?_, ?_⟩
        · have : a - t + (b - a) = b - t := by ring
          rw [this]; exact sub_ne_zero.mpr hbt
        · have : a - t + (b - a) = b - t := by ring
          rw [this, ← hj, Equiv.symm_apply_apply]; exact hj'
      subst hx'
      have ht : a - (a - t) = t := by ring
      rw [ht, ← hj, Equiv.symm_apply_apply]

/-- The remaining (ordered) cases need no hypothesis. -/
theorem uniq_ell_pt {c a : ZMod p} (k : α) :
    ∃! l : Ln p α, inc π (some (.inl c)) l ∧ inc π (some (.inr (a, k))) l := by
  by_cases hac : a = c
  · subst hac
    refine uniq_of π (some (.inl a)) ⟨rfl, rfl⟩ ?_
    rintro (_ | c' | ⟨j, t⟩) h1 h2
    · exact h2.elim
    · rw [show a = c' from h1]
    · exact absurd (h1 : a = t) (h2 : a ≠ t ∧ _).1
  · refine uniq_of π (some (.inr ((π (a - c)).symm k, c))) ⟨rfl, hac, by simp⟩ ?_
    rintro (_ | c' | ⟨j, t⟩) h1 h2
    · exact h2.elim
    · exact absurd ((h2 : a = c').trans (h1 : c = c').symm) hac
    · have h1' : c = t := h1
      subst h1'
      obtain ⟨-, hj⟩ := (h2 : a ≠ c ∧ π (a - c) j = k)
      rw [← hj, Equiv.symm_apply_apply]

theorem uniq_pt_pt_same {a : ZMod p} {k k' : α} (hk : k ≠ k') :
    ∃! l : Ln p α, inc π (some (.inr (a, k))) l ∧ inc π (some (.inr (a, k'))) l := by
  refine uniq_of π (some (.inl a)) ⟨rfl, rfl⟩ ?_
  rintro (_ | c' | ⟨j, t⟩) h1 h2
  · exact h1.elim
  · rw [show a = c' from h1]
  · exact absurd ((h1 : a ≠ t ∧ π (a - t) j = k).2.symm.trans (h2 : a ≠ t ∧ π (a - t) j = k').2)
      hk

theorem uniq_ell_ell {c c' : ZMod p} (hc : c ≠ c') :
    ∃! l : Ln p α, inc π (some (.inl c)) l ∧ inc π (some (.inl c')) l := by
  refine uniq_of π none ⟨trivial, trivial⟩ ?_
  rintro (_ | d | ⟨j, t⟩) h1 h2
  · rfl
  · exact absurd ((h1 : c = d).trans (h2 : c' = d).symm) hc
  · exact absurd ((h1 : c = t).trans (h2 : c' = t).symm) hc

theorem uniq_P_ell (c : ZMod p) :
    ∃! l : Ln p α, inc π none l ∧ inc π (some (.inl c)) l := by
  refine uniq_of π (some (.inl c)) ⟨trivial, rfl⟩ ?_
  rintro (_ | d | ⟨j, t⟩) h1 h2
  · exact h1.elim
  · rw [show c = d from h2]
  · exact h1.elim

theorem uniq_P_pt (c : ZMod p) (k : α) :
    ∃! l : Ln p α, inc π none l ∧ inc π (some (.inr (c, k))) l := by
  refine uniq_of π (some (.inl c)) ⟨trivial, rfl⟩ ?_
  rintro (_ | d | ⟨j, t⟩) h1 h2
  · exact h1.elim
  · rw [show c = d from h2]
  · exact h1.elim

theorem uniq_symm {x y : Pt p α} (h : ∃! l : Ln p α, inc π x l ∧ inc π y l) :
    ∃! l : Ln p α, inc π y l ∧ inc π x l := by
  simpa only [and_comm] using h

/-- **Proposition `prop:perm19` (a), "if" part for lines**: the condition on the `T_δ` gives
a unique line through any two points. -/
theorem lineThrough_of_STI (hST : ∀ δ : ZMod p, δ ≠ 0 → STI π δ) : LineThrough π := by
  rintro (_ | c | ⟨a, k⟩) (_ | c' | ⟨b, k'⟩) hxy
  · exact absurd rfl hxy
  · exact uniq_P_ell π c'
  · exact uniq_P_pt π b k'
  · exact uniq_symm π (uniq_P_ell π c)
  · exact uniq_ell_ell π (fun h => hxy (h ▸ rfl))
  · exact uniq_ell_pt π k'
  · exact uniq_symm π (uniq_P_pt π a k)
  · exact uniq_symm π (uniq_ell_pt π k)
  · by_cases hab : a = b
    · subst hab
      exact uniq_pt_pt_same π (fun h => hxy (h ▸ rfl))
    · exact uniq_pt_pt π hST hab k k'

/-- **Proposition `prop:perm19` (a), "only if" part**: if any two points lie on a unique line,
then every `T_δ` (`δ ≠ 0`) is sharply transitive. -/
theorem STI_of_lineThrough (h : LineThrough π) : ∀ δ : ZMod p, δ ≠ 0 → STI π δ := by
  intro δ hδ k k'
  have hne : (some (.inr (0, k)) : Pt p α) ≠ some (.inr (δ, k')) := by
    intro h'
    simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h'
    exact hδ h'.1.symm
  obtain ⟨l, ⟨h1, h2⟩, hu⟩ := h _ _ hne
  rcases l with _ | c | ⟨j, t⟩
  · exact h1.elim
  · exact absurd ((h1 : (0 : ZMod p) = c).trans (h2 : δ = c).symm) (Ne.symm hδ)
  · obtain ⟨h0t, hj⟩ := (h1 : (0 : ZMod p) ≠ t ∧ π (0 - t) j = k)
    obtain ⟨hδt, hj'⟩ := (h2 : δ ≠ t ∧ π (δ - t) j = k')
    refine ⟨-t, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact neg_ne_zero.mpr (Ne.symm h0t)
    · rw [neg_add_eq_sub]; exact sub_ne_zero.mpr hδt
    · rw [zero_sub] at hj
      rw [← hj, Equiv.symm_apply_apply, neg_add_eq_sub]; exact hj'
    · rintro x ⟨hx0, hxδ, hxk⟩
      have := hu (some (.inr ((π x).symm k, -x))) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at this
        rw [← this.2, neg_neg]
      · intro h0; apply hx0; rw [← neg_neg x, ← h0, neg_zero]
      · simp
      · intro h0; apply hxδ; rw [h0]; ring
      · rw [sub_neg_eq_add, add_comm]; exact hxk

theorem lineThrough_iff : LineThrough π ↔ ∀ δ : ZMod p, δ ≠ 0 → STI π δ :=
  ⟨STI_of_lineThrough π, lineThrough_of_STI π⟩

end Lines

/-- The counting step of the proof: in an incidence structure where two points lie on a unique
line and all lines and points have degree `n + 1 ≥ 2`, two lines meet in a unique point. -/
theorem point_on_of_lineThrough {P L : Type*} [Fintype P] [Fintype L] (inc : P → L → Prop)
    (n : ℕ) (hl : ∀ x y : P, x ≠ y → ∃! l : L, inc x l ∧ inc y l)
    (hon : ∀ l : L, (univ.filter fun x => inc x l).card = n + 1)
    (hth : ∀ x : P, (univ.filter fun l => inc x l).card = n + 1) (hn : 1 ≤ n) :
    ∀ l m : L, l ≠ m → ∃! x : P, inc x l ∧ inc x m := by
  intro l m hlm
  have huniq : ∀ x y, inc x l → inc x m → inc y l → inc y m → x = y := by
    intro x y hxl hxm hyl hym
    by_contra hxy
    obtain ⟨_, _, hu⟩ := hl x y hxy
    exact hlm ((hu l ⟨hxl, hyl⟩).trans (hu m ⟨hxm, hym⟩).symm)
  obtain ⟨x, hxm, hxl⟩ : ∃ x, inc x m ∧ ¬ inc x l := by
    by_contra hcon
    push Not at hcon
    have : 1 < (univ.filter fun x => inc x m).card := by rw [hon]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hab (huniq a b (hcon a ha) ha (hcon b hb) hb)
  let f : P → L := fun y => if h : x = y then m else Classical.choose (hl x y h).exists
  have hf : ∀ y, inc y l → inc x (f y) ∧ inc y (f y) := by
    intro y hy
    have h : x ≠ y := fun h => hxl (h ▸ hy)
    simp only [f, dif_neg h]
    exact Classical.choose_spec (hl x y h).exists
  let S := univ.filter fun y => inc y l
  let T := univ.filter fun l' => inc x l'
  have hsub : S.image f ⊆ T := by
    intro l' hl'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl'
    simp only [S, T, mem_filter, mem_univ, true_and] at hy ⊢
    exact (hf y hy).1
  have hinj : Set.InjOn f S := by
    intro y hy y' hy' hyy
    simp only [S, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
    by_contra hne
    obtain ⟨_, _, hu⟩ := hl y y' hne
    have e1 := hu (f y) ⟨(hf y hy).2, hyy ▸ (hf y' hy').2⟩
    have e2 := hu l ⟨hy, hy'⟩
    exact hxl (e2 ▸ e1 ▸ (hf y hy).1)
  have heq : S.image f = T := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj]
    simp only [S, T, hon, hth, le_refl]
  have hmT : m ∈ T := by simp [T, hxm]
  rw [← heq] at hmT
  obtain ⟨y, hy, hym⟩ := Finset.mem_image.mp hmT
  simp only [S, mem_filter, mem_univ, true_and] at hy
  have hyl : inc y m := hym ▸ (hf y hy).2
  exact ⟨y, ⟨hy, hyl⟩, fun z hz => huniq z y hz.1 hz.2 hy hyl⟩

section Plane

variable [NeZero p] [Fintype α] (π : ZMod p → Perm α)

theorem card_ne (t : ZMod p) : (univ.filter fun c : ZMod p => c ≠ t).card = p - 1 := by
  rw [Finset.filter_ne' univ t, Finset.card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

theorem sum_cond_perm (σ : Perm α) (b : Prop) [Decidable b] (k : α) :
    (∑ j : α, if b ∧ σ j = k then 1 else 0 : ℕ) = if b then 1 else 0 := by
  by_cases hb : b
  · simp only [hb, true_and, if_true]
    rw [Finset.sum_boole]
    have : (univ.filter fun j => σ j = k) = {σ.symm k} := by
      ext j; simp [Equiv.eq_symm_apply]
    rw [this]; simp
  · simp [hb]

theorem card_on_line (hp : Fintype.card α + 2 = p) (l : Ln p α) :
    (univ.filter fun x => inc π x l).card = Fintype.card α + 1 + 1 := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases l with _ | c | ⟨j, t⟩
  · simp [inc, ZMod.card]; omega
  · have e1 : (if inc π none (some (.inl c)) then 1 else 0 : ℕ) = 1 := by simp [inc]
    have e2 : ∀ c', (if inc π (some (.inl c')) (some (.inl c)) then 1 else 0 : ℕ) =
        if c' = c then 1 else 0 := by
      intro c'; by_cases h : c' = c <;> simp [inc, h]
    have e3 : ∀ c', (∑ k : α, if inc π (some (.inr (c', k))) (some (.inl c)) then 1 else 0 : ℕ) =
        if c' = c then Fintype.card α else 0 := by
      intro c'; by_cases h : c' = c <;> simp [inc, h]
    simp only [e1, e2, e3, Finset.sum_ite_eq', mem_univ, if_true]
    omega
  · have e1 : (if inc π none (some (.inr (j, t))) then 1 else 0 : ℕ) = 0 := by simp [inc]
    have e2 : ∀ c', (if inc π (some (.inl c')) (some (.inr (j, t))) then 1 else 0 : ℕ) =
        if c' = t then 1 else 0 := by
      intro c'; by_cases h : c' = t <;> simp [inc, h]
    have e3 : ∀ c', (∑ k : α, if inc π (some (.inr (c', k))) (some (.inr (j, t))) then 1 else 0
        : ℕ) = if c' ≠ t then 1 else 0 := by
      intro c'
      have : ∀ k, (if inc π (some (.inr (c', k))) (some (.inr (j, t))) then 1 else 0 : ℕ) =
          if c' ≠ t ∧ π (c' - t) j = k then 1 else 0 := fun k => if_congr Iff.rfl rfl rfl
      simp only [this]
      by_cases h : c' = t <;> simp [h]
    simp only [e1, e2, e3, Finset.sum_ite_eq', mem_univ, if_true, zero_add]
    rw [Finset.sum_boole, card_ne]
    simp only [Nat.cast_id]
    omega

theorem card_through (hp : Fintype.card α + 2 = p) (x : Pt p α) :
    (univ.filter fun l => inc π x l).card = Fintype.card α + 1 + 1 := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases x with _ | c | ⟨c, k⟩
  · simp [inc, ZMod.card]; omega
  · have e1 : (if inc π (some (.inl c)) none then 1 else 0 : ℕ) = 1 := by simp [inc]
    have e2 : ∀ d, (if inc π (some (.inl c)) (some (.inl d)) then 1 else 0 : ℕ) =
        if c = d then 1 else 0 := by
      intro d; by_cases h : c = d <;> simp [inc, h]
    have e3 : ∀ j, (∑ t : ZMod p, if inc π (some (.inl c)) (some (.inr (j, t))) then 1 else 0
        : ℕ) = 1 := by
      intro j
      have : ∀ t, (if inc π (some (.inl c)) (some (.inr (j, t))) then 1 else 0 : ℕ) =
          if c = t then 1 else 0 := by
        intro t; by_cases h : c = t <;> simp [inc, h]
      simp only [this, Finset.sum_ite_eq, mem_univ, if_true]
    simp only [e1, e2, e3, Finset.sum_ite_eq, mem_univ, if_true, Finset.sum_const, card_univ,
      smul_eq_mul, mul_one]
    omega
  · have e1 : (if inc π (some (.inr (c, k))) none then 1 else 0 : ℕ) = 0 := by simp [inc]
    have e2 : ∀ d, (if inc π (some (.inr (c, k))) (some (.inl d)) then 1 else 0 : ℕ) =
        if c = d then 1 else 0 := by
      intro d; by_cases h : c = d <;> simp [inc, h]
    have e3 : ∀ t, (∑ j : α, if inc π (some (.inr (c, k))) (some (.inr (j, t))) then 1 else 0
        : ℕ) = if c ≠ t then 1 else 0 := by
      intro t
      rw [← sum_cond_perm (π (c - t)) (c ≠ t) k]
      exact Finset.sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl
    rw [Finset.sum_comm]
    simp only [e1, e2, e3, Finset.sum_ite_eq, mem_univ, if_true, zero_add]
    rw [Finset.sum_boole]
    have : (univ.filter fun t : ZMod p => c ≠ t) = univ.filter fun t => t ≠ c := by
      ext t; simp [eq_comm]
    rw [this, card_ne]
    simp only [Nat.cast_id]
    omega

theorem card_pt (hp : Fintype.card α + 2 = p) :
    Fintype.card (Pt p α) = (Fintype.card α + 1) ^ 2 + (Fintype.card α + 1) + 1 := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, ZMod.card]
  subst hp; ring

theorem card_ln (hp : Fintype.card α + 2 = p) :
    Fintype.card (Ln p α) = (Fintype.card α + 1) ^ 2 + (Fintype.card α + 1) + 1 := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, ZMod.card]
  subst hp; ring

/-- **Proposition `prop:perm19` (a), construction**: permutations with all `T_δ` sharply
transitive give a projective plane of order `n = |α| + 1` (here `p = n + 1`). -/
noncomputable def plane (hp : Fintype.card α + 2 = p)
    (hST : ∀ δ : ZMod p, δ ≠ 0 → STI π δ) :
    ProjectivePlane (Pt p α) (Ln p α) (Fintype.card α + 1) where
  inc := inc π
  line_through := lineThrough_of_STI π hST
  point_on := point_on_of_lineThrough (inc π) (Fintype.card α + 1) (lineThrough_of_STI π hST)
    (card_on_line π hp) (card_through π hp) (by omega)
  card_on_line := card_on_line π hp
  card_through := card_through π hp
  card_points := card_pt hp
  card_lines := card_ln hp

/-- The collineation `σ` on points: `ℓ_c ↦ ℓ_{c+1}`, `(c, k) ↦ (c + 1, k)`. -/
def sigP (s : ZMod p) : Perm (Pt p α) :=
  optionCongr (sumCongr (Equiv.addRight s) (prodCongr (Equiv.addRight s) (Equiv.refl α)))

/-- The collineation `σ` on lines: `m_c ↦ m_{c+1}`, `L_{j,t} ↦ L_{j,t+1}`. -/
def sigL (s : ZMod p) : Perm (Ln p α) :=
  optionCongr (sumCongr (Equiv.addRight s) (prodCongr (Equiv.refl α) (Equiv.addRight s)))

omit [NeZero p] [Fintype α] in
theorem sigP_pow (k : ℕ) : (sigP (α := α) (1 : ZMod p)) ^ k = sigP (k : ZMod p) := by
  induction k with
  | zero => ext x; rcases x with _ | c | ⟨c, k⟩ <;> simp [sigP]
  | succ k ih =>
    rw [pow_succ, ih]; ext x; rcases x with _ | c | ⟨c, k⟩ <;> simp [sigP, add_assoc, add_comm (1 : ZMod p)]

omit [NeZero p] [Fintype α] in
theorem sigL_pow (k : ℕ) : (sigL (α := α) (1 : ZMod p)) ^ k = sigL (k : ZMod p) := by
  induction k with
  | zero => ext x; rcases x with _ | c | ⟨j, t⟩ <;> simp [sigL]
  | succ k ih =>
    rw [pow_succ, ih]; ext x; rcases x with _ | c | ⟨j, t⟩ <;> simp [sigL, add_assoc, add_comm (1 : ZMod p)]

omit [NeZero p] [Fintype α] in
theorem inc_sig (s : ZMod p) (x : Pt p α) (l : Ln p α) :
    inc π (sigP s x) (sigL s l) ↔ inc π x l := by
  rcases x with _ | c | ⟨c, k⟩ <;> rcases l with _ | d | ⟨j, t⟩ <;>
    simp [sigP, sigL, inc, add_sub_add_right_eq_sub]

/-- The collineation `σ` of the plane of `plane`. -/
noncomputable def sigma (hp : Fintype.card α + 2 = p) (hST : ∀ δ : ZMod p, δ ≠ 0 → STI π δ) :
    Collineation (plane π hp hST) where
  toP := sigP 1
  toL := sigL 1
  inc_iff := inc_sig π 1

/-- `σ^p = 1`, `σ ≠ 1`, and `σ` fixes the point `P` and the line `ℓ`, with `P ∉ ℓ`. -/
theorem sigma_props (hp : Fintype.card α + 2 = p) (hST : ∀ δ : ZMod p, δ ≠ 0 → STI π δ) :
    (sigma π hp hST).toP ^ p = 1 ∧ (sigma π hp hST).toL ^ p = 1 ∧
    (sigma π hp hST).toP ≠ 1 ∧
    (sigma π hp hST).toP none = none ∧ (sigma π hp hST).toL none = none ∧
    ¬ (plane π hp hST).inc none none := by
  refine ⟨?_, ?_, ?_, rfl, rfl, id⟩
  · show sigP 1 ^ p = 1
    rw [sigP_pow, ZMod.natCast_self]; ext x; rcases x with _ | c | ⟨c, k⟩ <;> simp [sigP]
  · show sigL 1 ^ p = 1
    rw [sigL_pow, ZMod.natCast_self]; ext x; rcases x with _ | c | ⟨j, t⟩ <;> simp [sigL]
  · intro h
    have := congrArg (fun g : Perm (Pt p α) => g (some (.inl 0))) h
    simp only [sigma, sigP, optionCongr_apply, Option.map_some, sumCongr_apply, Sum.map_inl,
      coe_addRight, zero_add, Perm.coe_one, id_eq, Option.some.injEq, Sum.inl.injEq] at this
    have h1 : (1 : ZMod p) ≠ 0 := by
      have : Fact (1 < p) := ⟨by omega⟩
      exact one_ne_zero
    exact h1 this

end Plane

section Link

variable [NeZero p] [Fintype α] (π : ZMod p → Perm α)

/-- The indexed condition `STI` and the set condition `TDelta.SharplyTransitive (TDelta.T π δ)`
agree when `|α| + 2 = p` and `δ ≠ 0` (for the set form, the `p - 2` elements must be distinct,
which follows by counting). -/
theorem STI_iff_sharplyTransitive (hp : Fintype.card α + 2 = p) {δ : ZMod p} (hδ : δ ≠ 0) :
    STI π δ ↔ TDelta.SharplyTransitive (TDelta.T π δ) := by
  constructor
  · intro h u v
    obtain ⟨x, ⟨hx0, hxδ, hxk⟩, hxu⟩ := h u v
    refine ⟨π (x + δ) * (π x)⁻¹, ⟨⟨x, hx0, hxδ, rfl⟩, by simpa [Perm.inv_def] using hxk⟩, ?_⟩
    rintro g ⟨⟨y, hy0, hyδ, rfl⟩, hyk⟩
    rw [hxu y ⟨hy0, hyδ, by simpa [Perm.inv_def] using hyk⟩]
  · intro h k k'
    obtain ⟨g, ⟨⟨x, hx0, hxδ, rfl⟩, hxk⟩, -⟩ := h k k'
    refine ⟨x, ⟨hx0, hxδ, by simpa [Perm.inv_def] using hxk⟩, ?_⟩
    rintro y ⟨hy0, hyδ, hyk⟩
    let I : Finset (ZMod p) := univ.filter fun x => x ≠ 0 ∧ x + δ ≠ 0
    have hI : I = (univ.erase 0).erase (-δ) := by
      ext z; simp [I, and_comm, eq_neg_iff_add_eq_zero]
    have hcard : I.card ≤ (univ : Finset α).card := by
      rw [hI, card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_univ]
      · omega
      · simpa using hδ
    have := Finset.inj_on_of_surj_on_of_card_le (s := I) (t := univ)
      (fun z _ => π (z + δ) ((π z).symm k)) (fun _ _ => mem_univ _) ?_ hcard
      (a₁ := y) (by simp [I, hy0, hyδ]) (a₂ := x) (by simp [I, hx0, hxδ])
      (by show π (y + δ) ((π y).symm k) = π (x + δ) ((π x).symm k); rw [hyk]; simpa [Perm.inv_def] using hxk.symm)
    · exact this
    · intro v _
      obtain ⟨g, ⟨⟨z, hz0, hzδ, rfl⟩, hzk⟩, -⟩ := h k v
      exact ⟨z, by simp [I, hz0, hzδ], by simpa [Perm.inv_def] using hzk⟩

end Link

end Plane18.Order19
