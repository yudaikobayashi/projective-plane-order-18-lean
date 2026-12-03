import Plane18.SmallWords.Mod4

/-!
# Proposition `w24` of `small-words.tex` (local structure of an even set of size 24)

For `n = 18` and an even set `S` of `24` points, with `x_k` the number of lines meeting `S` in
`k` points (`nLines pl S k`):

* `w24_meet_cases`: `x_k = 0` for `k ∉ {0, 2, 4, 6}`;
* `w24_point_cases`: each point of `S` lies on two `4`-lines or on one `6`-line
  (and on no other line meeting `S` in more than `2` points);
* `w24_counts`: `x₄ + 3x₆ = 12`, `x₂ = 204 + 3x₆`, `x₀ + x₆ = 127`;
* `w24_six_disjoint`: two `6`-lines have no common point of `S`;
* `w24_degree`: every `4`-line meets exactly `4` other `4`-lines inside `S` (the graph `G` is
  `4`-regular; it is simple since two lines share at most one point);
* `w24_x6_ne_3`: `x₆ ≠ 3`;
* `w24_four`: item (1): if `x₆ = 4`, no point lies on exactly three `6`-lines.

Item (2) (`x₆ = 2`, octahedron) is not formalized.
-/

open Finset
open scoped Classical

namespace Plane18

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L]

/-- `x_k`: the number of lines meeting `S` in `k` points. -/
noncomputable def nLines {n : ℕ} (pl : ProjectivePlane P L n) (S : Finset P) (k : ℕ) : ℕ :=
  (univ.filter fun ℓ => pl.meet S ℓ = k).card

variable {pl : ProjectivePlane P L 18} {S : Finset P}

section W24

variable (hS : pl.IsEvenSet S) (h24 : S.card = 24)
include hS h24

lemma w24_pencil_sum {s : P} (hs : s ∈ S) : ∑ ℓ ∈ pl.pencil s, (pl.meet S ℓ : ℤ) = 42 := by
  rw [pl.pencil_sum_int, if_pos hs, h24]; norm_num

omit h24 in
lemma w24_ge2 {s : P} (hs : s ∈ S) {ℓ : L} (h : pl.inc s ℓ) : 2 ≤ pl.meet S ℓ := by
  have h1 := pl.one_le_meet hs h
  have h2 := Nat.even_iff.mp (hS ℓ)
  omega

lemma w24_le6 {s : P} (hs : s ∈ S) {ℓ : L} (h : pl.inc s ℓ) : pl.meet S ℓ ≤ 6 := by
  have hsum : ∑ ℓ ∈ pl.pencil s, ((pl.meet S ℓ : ℤ) - 2) = 4 := by
    rw [Finset.sum_sub_distrib, w24_pencil_sum hS h24 hs, Finset.sum_const, pl.card_pencil]
    norm_num
  have := Finset.single_le_sum (f := fun ℓ => (pl.meet S ℓ : ℤ) - 2)
    (fun k hk => by
      have := w24_ge2 hS hs ((pl.mem_pencil).mp hk)
      omega) ((pl.mem_pencil).mpr h)
  omega

/-- `x_k = 0` for `k ∉ {0, 2, 4, 6}`. -/
theorem w24_meet_cases (ℓ : L) :
    pl.meet S ℓ = 0 ∨ pl.meet S ℓ = 2 ∨ pl.meet S ℓ = 4 ∨ pl.meet S ℓ = 6 := by
  by_cases h0 : pl.meet S ℓ = 0
  · exact Or.inl h0
  obtain ⟨s, hs, hsl⟩ := pl.exists_mem_of_one_le_meet (by omega : 1 ≤ pl.meet S ℓ)
  have h1 := w24_ge2 hS hs hsl
  have h2 := w24_le6 hS h24 hs hsl
  have h3 := Nat.even_iff.mp (hS ℓ)
  omega

/-- Each point of `S` lies on two `4`-lines and no `6`-line, or on one `6`-line and no
`4`-line. -/
theorem w24_point_cases {s : P} (hs : s ∈ S) :
    (((pl.pencil s).filter fun ℓ => pl.meet S ℓ = 4).card = 2 ∧
      ((pl.pencil s).filter fun ℓ => pl.meet S ℓ = 6).card = 0) ∨
    (((pl.pencil s).filter fun ℓ => pl.meet S ℓ = 4).card = 0 ∧
      ((pl.pencil s).filter fun ℓ => pl.meet S ℓ = 6).card = 1) := by
  have e : ∀ ℓ ∈ pl.pencil s, (pl.meet S ℓ : ℤ)
      = 2 + (if pl.meet S ℓ = 4 then 2 else 0) + (if pl.meet S ℓ = 6 then 4 else 0) := by
    intro ℓ hℓ
    have h1 := w24_ge2 hS hs ((pl.mem_pencil).mp hℓ)
    rcases w24_meet_cases hS h24 ℓ with h | h | h | h
    · omega
    all_goals simp [h]
  have hsum := w24_pencil_sum hS h24 hs
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    pl.card_pencil, sum_ind, sum_ind] at hsum
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum
  omega

/-- The three counting identities. -/
theorem w24_counts :
    nLines pl S 4 + 3 * nLines pl S 6 = 12 ∧ nLines pl S 2 = 204 + 3 * nLines pl S 6 ∧
    nLines pl S 0 + nLines pl S 6 = 127 := by
  have hc := w24_meet_cases hS h24
  have e1 : ∀ ℓ, (pl.meet S ℓ : ℤ) = (if pl.meet S ℓ = 2 then 2 else 0)
      + (if pl.meet S ℓ = 4 then 4 else 0) + (if pl.meet S ℓ = 6 then 6 else 0) := by
    intro ℓ; rcases hc ℓ with h | h | h | h <;> simp [h]
  have e2 : ∀ ℓ, (pl.meet S ℓ : ℤ) ^ 2 = (if pl.meet S ℓ = 2 then 4 else 0)
      + (if pl.meet S ℓ = 4 then 16 else 0) + (if pl.meet S ℓ = 6 then 36 else 0) := by
    intro ℓ; rcases hc ℓ with h | h | h | h <;> simp [h]
  have e0 : ∀ ℓ : L, (1 : ℤ) = (if pl.meet S ℓ = 0 then 1 else 0)
      + (if pl.meet S ℓ = 2 then 1 else 0) + (if pl.meet S ℓ = 4 then 1 else 0)
      + (if pl.meet S ℓ = 6 then 1 else 0) := by
    intro ℓ; rcases hc ℓ with h | h | h | h <;> simp [h]
  have s1 : ∑ ℓ, (pl.meet S ℓ : ℤ) = 19 * 24 := by
    have := pl.sum_meet S; rw [h24] at this; exact_mod_cast this
  have s2 : ∑ ℓ, (pl.meet S ℓ : ℤ) ^ 2 = 24 * 42 := by
    have := pl.sum_meet_sq S; rw [h24] at this; exact_mod_cast this
  have s0 : ∑ _ℓ : L, (1 : ℤ) = 343 := by
    rw [Finset.sum_const, Finset.card_univ, pl.card_lines]; norm_num
  rw [Finset.sum_congr rfl fun ℓ _ => e1 ℓ] at s1
  rw [Finset.sum_congr rfl fun ℓ _ => e2 ℓ] at s2
  rw [Finset.sum_congr rfl fun ℓ _ => e0 ℓ] at s0
  simp only [Finset.sum_add_distrib, sum_ind] at s0 s1 s2
  unfold nLines
  omega

/-- Two distinct `6`-lines have no common point of `S`. -/
theorem w24_six_disjoint {ℓ ℓ' : L} (hne : ℓ ≠ ℓ') (h : pl.meet S ℓ = 6) (h' : pl.meet S ℓ' = 6)
    {s : P} (hs : s ∈ S) (hl : pl.inc s ℓ) (hl' : pl.inc s ℓ') : False := by
  have hsub : ({ℓ, ℓ'} : Finset L) ⊆ (pl.pencil s).filter fun k => pl.meet S k = 6 := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mem_filter.mpr ⟨(pl.mem_pencil).mpr hl, h⟩
    · exact mem_filter.mpr ⟨(pl.mem_pencil).mpr hl', h'⟩
  have := card_le_card hsub
  rw [card_pair hne] at this
  rcases w24_point_cases hS h24 hs with ⟨-, h6⟩ | ⟨-, h6⟩ <;> omega

/-- The graph of `4`-lines is `4`-regular: a `4`-line `ℓ` meets exactly four other `4`-lines
in a point of `S`. -/
theorem w24_degree {ℓ : L} (hℓ : pl.meet S ℓ = 4) :
    (univ.filter fun ℓ' => pl.meet S ℓ' = 4 ∧ ℓ' ≠ ℓ ∧
      1 ≤ pl.meet (S.filter fun x => pl.inc x ℓ) ℓ').card = 4 := by
  set T := S.filter fun x => pl.inc x ℓ with hT
  have hTc : T.card = 4 := hℓ
  have hsum := pl.sum_card_pencil_filter T (fun ℓ' => pl.meet S ℓ' = 4 ∧ ℓ' ≠ ℓ)
  have hone : ∀ Q ∈ T, ((pl.pencil Q).filter fun ℓ' => pl.meet S ℓ' = 4 ∧ ℓ' ≠ ℓ).card = 1 := by
    intro Q hQ
    obtain ⟨hQS, hQl⟩ := mem_filter.mp hQ
    have hmem : ℓ ∈ (pl.pencil Q).filter fun k => pl.meet S k = 4 :=
      mem_filter.mpr ⟨(pl.mem_pencil).mpr hQl, hℓ⟩
    have h2 : ((pl.pencil Q).filter fun k => pl.meet S k = 4).card = 2 := by
      have := Finset.card_pos.mpr ⟨ℓ, hmem⟩
      rcases w24_point_cases hS h24 hQS with ⟨h4, -⟩ | ⟨h4, -⟩ <;> omega
    have e : ((pl.pencil Q).filter fun ℓ' => pl.meet S ℓ' = 4 ∧ ℓ' ≠ ℓ)
        = ((pl.pencil Q).filter fun k => pl.meet S k = 4).erase ℓ := by
      ext k; simp only [mem_filter, mem_erase]; tauto
    rw [e, card_erase_of_mem hmem, h2]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one, hTc] at hsum
  have h01 : ∀ m ∈ univ.filter (fun ℓ' => pl.meet S ℓ' = 4 ∧ ℓ' ≠ ℓ),
      pl.meet T m = if 1 ≤ pl.meet T m then 1 else 0 := by
    intro m hm
    have hne : ℓ ≠ m := Ne.symm (mem_filter.mp hm).2.2
    have := pl.meet_filter_le_one S hne
    rw [← hT] at this
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h01, ← Finset.card_filter, Finset.filter_filter] at hsum
  refine Eq.trans ?_ hsum.symm
  congr 1
  ext k; simp only [mem_filter, mem_univ, true_and, and_assoc]

/-- `x₆ ≠ 3`: otherwise `x₄ = 3`, but a `4`-line has four distinct `4`-line neighbours. -/
theorem w24_x6_ne_3 : nLines pl S 6 ≠ 3 := by
  intro h6
  have h4 : nLines pl S 4 = 3 := by have := (w24_counts hS h24).1; omega
  obtain ⟨ℓ, hℓ⟩ : (univ.filter fun ℓ => pl.meet S ℓ = 4).Nonempty := by
    rw [← Finset.card_pos]; unfold nLines at h4; omega
  have hℓ4 : pl.meet S ℓ = 4 := (mem_filter.mp hℓ).2
  have hd := w24_degree hS h24 hℓ4
  have hsub : (univ.filter fun ℓ' => pl.meet S ℓ' = 4 ∧ ℓ' ≠ ℓ ∧
      1 ≤ pl.meet (S.filter fun x => pl.inc x ℓ) ℓ') ⊆
      (univ.filter fun ℓ => pl.meet S ℓ = 4).erase ℓ := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, mem_erase] at hk ⊢
    exact ⟨hk.2.1, hk.1⟩
  have := card_le_card hsub
  rw [card_erase_of_mem hℓ] at this
  unfold nLines at h4
  omega

/-- Item (1): if `x₆ = 4`, no point lies on exactly three `6`-lines (so the four `6`-lines are
concurrent or no three of them are concurrent). -/
theorem w24_four (h6 : nLines pl S 6 = 4) (Q : P) :
    ((pl.pencil Q).filter fun ℓ => pl.meet S ℓ = 6).card ≠ 3 := by
  intro h3
  have h4 : nLines pl S 4 = 0 := by have := (w24_counts hS h24).1; omega
  have no4 : ∀ ℓ, pl.meet S ℓ ≠ 4 := by
    intro ℓ hℓ
    have : ℓ ∈ univ.filter fun ℓ => pl.meet S ℓ = 4 := mem_filter.mpr ⟨mem_univ _, hℓ⟩
    unfold nLines at h4
    rw [Finset.card_eq_zero] at h4
    rw [h4] at this; exact absurd this (Finset.notMem_empty _)
  -- `Q ∉ S`
  have hQS : Q ∉ S := by
    intro hQ
    rcases w24_point_cases hS h24 hQ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  -- the fourth `6`-line `M`
  set F := univ.filter fun ℓ => pl.meet S ℓ = 6 with hF
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (p := fun ℓ => pl.inc Q ℓ)
  have e : (F.filter fun ℓ => pl.inc Q ℓ) = (pl.pencil Q).filter fun ℓ => pl.meet S ℓ = 6 := by
    ext k; simp only [hF, mem_filter, mem_univ, true_and]; tauto
  rw [e, h3, show F.card = 4 from h6] at hsplit
  obtain ⟨M, hM⟩ := Finset.card_eq_one.mp (show (F.filter fun ℓ => ¬ pl.inc Q ℓ).card = 1 by omega)
  have hMmem : M ∈ F.filter fun ℓ => ¬ pl.inc Q ℓ := by rw [hM]; exact mem_singleton_self M
  have hMQ : ¬ pl.inc Q M := (mem_filter.mp hMmem).2
  -- lines through `Q` other than the `6`-lines miss `S`
  have hzero : ∀ ℓ ∈ pl.pencil Q, pl.meet S ℓ ≠ 6 → pl.meet S ℓ = 0 := by
    intro ℓ hℓ h6ℓ
    have hQl := (pl.mem_pencil).mp hℓ
    have hMl : M ≠ ℓ := by rintro rfl; exact hMQ hQl
    have hsub : S.filter (fun x => pl.inc x ℓ)
        ⊆ (S.filter fun x => pl.inc x M).filter fun x => pl.inc x ℓ := by
      intro p hp
      obtain ⟨hpS, hpl⟩ := mem_filter.mp hp
      -- the `6`-line through `p`
      have hp6 : ((pl.pencil p).filter fun k => pl.meet S k = 6).card = 1 := by
        have hp4 : ((pl.pencil p).filter fun k => pl.meet S k = 4).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; exact no4 k
        rcases w24_point_cases hS h24 hpS with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
      obtain ⟨N, hN⟩ := Finset.card_eq_one.mp hp6
      have hNmem : N ∈ (pl.pencil p).filter fun k => pl.meet S k = 6 := by
        rw [hN]; exact mem_singleton_self N
      obtain ⟨hpN, hN6⟩ := mem_filter.mp hNmem
      rw [pl.mem_pencil] at hpN
      have hNQ : ¬ pl.inc Q N := by
        intro hQN
        have hpQ : p ≠ Q := by rintro rfl; exact hQS hpS
        have := pl.line_unique hpQ hpl hQl hpN hQN
        rw [this] at h6ℓ; exact h6ℓ hN6
      have hNF : N ∈ F.filter fun ℓ => ¬ pl.inc Q ℓ :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hN6⟩, hNQ⟩
      rw [hM, mem_singleton] at hNF
      subst hNF
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpS, hpN⟩, hpl⟩
    have h1 : pl.meet S ℓ ≤ 1 := (card_le_card hsub).trans (pl.meet_filter_le_one S hMl)
    have h2 := Nat.even_iff.mp (hS ℓ)
    omega
  have hs := pl.pencil_sum_int S Q
  rw [if_neg hQS, h24] at hs
  have e2 : ∀ ℓ ∈ pl.pencil Q, (pl.meet S ℓ : ℤ) = if pl.meet S ℓ = 6 then 6 else 0 := by
    intro ℓ hℓ
    split_ifs with h
    · rw [h]; norm_num
    · rw [hzero ℓ hℓ h]; norm_num
  rw [Finset.sum_congr rfl e2, sum_ind, h3] at hs
  norm_num at hs

end W24

end ProjectivePlane

end Plane18
