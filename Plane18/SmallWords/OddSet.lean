import Plane18.SmallWords.Counting

/-!
# Odd sets of size `n + 5` (Theorem `odd` of `small-words.tex`)

A point set `T` is *odd* if every line meets it in an odd number of points.

* `no_odd_set`: a projective plane of order `n > 16` has no odd set of size `n + 5`.
* `odd_set_sixteen`: for `n = 16`, an odd set of size `21` meets every line in `1` or `5` points,
  there are exactly `21` lines meeting it in `5` points, and with these lines it is a projective
  plane of order `4` (`oddSetPlane`).
* `IsSubplane.isOddSet`: conversely, a subplane of order `4` of a plane of order `16` is an odd
  set (of size `21`).
* `no_odd_set_23`: for `n = 18` there is no odd set of size `23`, i.e. every word of weight `24`
  of the extended code is an even set.

Proof (as in the paper).  Through a point `x ∉ T` the `n + 1` lines meet `T` in odd numbers
summing to `n + 5`, so each is at most `5`.  A line contained in `T` is impossible (here we argue
directly: through a point of `T` off that line every line meets `T` in at least `3` points, giving
`3(n+1) ≤ 2n + 5`).  So every line meets `T` in `k ∈ {1,3,5}` points, and the three counts give
`∑ (k - 1)(k - 5) = n (n - 16)`, while each term is `≤ 0`.
-/

open Finset
open scoped Classical

namespace Plane18

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n)

/-- `T` is an odd set: every line meets `T` in an odd number of points. -/
def IsOddSet (T : Finset P) : Prop := ∀ ℓ : L, Odd (pl.meet T ℓ)

/-- The lines through `x`. -/
noncomputable abbrev pencil (x : P) : Finset L := univ.filter fun ℓ => pl.inc x ℓ

lemma card_pencil (x : P) : (pl.pencil x).card = n + 1 := pl.card_through x

/-- `∑_s f = ∑_s (f - 1) + |s|` when all values are positive. -/
lemma sum_eq_sum_pred_add {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, (f i - 1) + s.card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by have := h i hi; omega

variable {pl}

/-- A line through a point outside an odd set of size `n + 5` meets it in at most `5` points. -/
lemma meet_le_five_of_not_mem {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = n + 5)
    {x : P} (hx : x ∉ T) {ℓ : L} (hℓ : pl.inc x ℓ) : pl.meet T ℓ ≤ 5 := by
  have hs : ∑ ℓ ∈ pl.pencil x, pl.meet T ℓ = _ := pl.sum_meet_pencil T x
  rw [if_neg hx, hc] at hs
  have hpos : ∀ m ∈ pl.pencil x, 1 ≤ pl.meet T m := fun m _ => (hT m).pos
  rw [sum_eq_sum_pred_add _ _ hpos, pl.card_pencil] at hs
  have hmem : ℓ ∈ pl.pencil x := by simp [hℓ]
  have : pl.meet T ℓ - 1 ≤ ∑ m ∈ pl.pencil x, (pl.meet T m - 1) :=
    Finset.single_le_sum (f := fun m => pl.meet T m - 1) (fun _ _ => Nat.zero_le _) hmem
  omega

/-- No line is contained in an odd set of size `n + 5` (for `n > 2`). -/
lemma not_line_subset {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = n + 5) (hn : 2 < n)
    (ℓ : L) (hsub : ∀ x, pl.inc x ℓ → x ∈ T) : False := by
  -- the points of `T` on `ℓ` are all `n + 1` points of `ℓ`
  have hon : (T.filter fun x => pl.inc x ℓ) = univ.filter fun x => pl.inc x ℓ := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := T) (p := fun x => pl.inc x ℓ)
  rw [hon, pl.card_on_line, hc] at hcard
  obtain ⟨x, hx⟩ : (T.filter fun x => ¬ pl.inc x ℓ).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [mem_filter] at hx
  obtain ⟨hxT, hxℓ⟩ := hx
  have hs : ∑ ℓ ∈ pl.pencil x, pl.meet T ℓ = _ := pl.sum_meet_pencil T x
  rw [if_pos hxT, hc] at hs
  have hge : ∀ m ∈ pl.pencil x, 3 ≤ pl.meet T m := by
    intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    have hne : m ≠ ℓ := by rintro rfl; exact hxℓ hm
    obtain ⟨y, ⟨hym, hyℓ⟩, -⟩ := pl.point_on m ℓ hne
    have hyx : y ≠ x := by rintro rfl; exact hxℓ hyℓ
    have h2 : ({x, y} : Finset P) ⊆ T.filter fun z => pl.inc z m := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hxT, hm⟩
      · exact mem_filter.mpr ⟨hsub _ hyℓ, hym⟩
    have h2' := Finset.card_le_card h2
    rw [Finset.card_pair hyx.symm] at h2'
    have hodd := hT m
    unfold meet at hodd ⊢
    rcases hodd with ⟨k, hk⟩
    omega
  have h3 : 3 * (n + 1) ≤ ∑ ℓ ∈ pl.pencil x, pl.meet T ℓ :=
    calc 3 * (n + 1) = (pl.pencil x).card • 3 := by rw [pl.card_pencil, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ hge
  omega

/-- Every line meets an odd set of size `n + 5` (`n > 2`) in `1`, `3` or `5` points. -/
lemma meet_mem {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = n + 5) (hn : 2 < n) (ℓ : L) :
    pl.meet T ℓ = 1 ∨ pl.meet T ℓ = 3 ∨ pl.meet T ℓ = 5 := by
  have hle : pl.meet T ℓ ≤ 5 := by
    by_cases h : ∃ x, pl.inc x ℓ ∧ x ∉ T
    · obtain ⟨x, hxℓ, hx⟩ := h
      exact meet_le_five_of_not_mem hT hc hx hxℓ
    · push_neg at h
      exact (not_line_subset hT hc hn ℓ h).elim
  obtain ⟨k, hk⟩ := hT ℓ
  omega

/-- The key identity `∑_ℓ (k_ℓ - 1)(k_ℓ - 5) = n (n - 16)` for any set of size `n + 5`. -/
lemma sum_quadratic (T : Finset P) (hc : T.card = n + 5) :
    ∑ ℓ, ((pl.meet T ℓ : ℤ) - 1) * ((pl.meet T ℓ : ℤ) - 5) = (n : ℤ) * (n - 16) := by
  have h2 := pl.sum_meet_sq T
  have h1 := pl.sum_meet T
  have h0 : (univ : Finset L).card = n ^ 2 + n + 1 := by rw [card_univ, pl.card_lines]
  have e : ∀ ℓ : L, ((pl.meet T ℓ : ℤ) - 1) * ((pl.meet T ℓ : ℤ) - 5)
      = ((pl.meet T ℓ ^ 2 : ℕ) : ℤ) - 6 * (pl.meet T ℓ : ℤ) + 5 := by
    intro ℓ; push_cast; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    h0, ← Nat.cast_sum, ← Nat.cast_sum, h2, h1, hc]
  push_cast
  ring

/-- **Theorem `odd`, first part.**  A projective plane of order `n > 16` has no odd set of
size `n + 5`. -/
theorem no_odd_set (hn : 16 < n) (T : Finset P) (hT : pl.IsOddSet T) (hc : T.card = n + 5) :
    False := by
  have hq := sum_quadratic (pl := pl) T hc
  have hle : ∑ ℓ, ((pl.meet T ℓ : ℤ) - 1) * ((pl.meet T ℓ : ℤ) - 5) ≤ 0 := by
    apply Finset.sum_nonpos
    intro ℓ _
    rcases meet_mem hT hc (by omega) ℓ with h | h | h <;> rw [h] <;> norm_num
  rw [hq] at hle
  have : (16 : ℤ) < n := by exact_mod_cast hn
  nlinarith

/-- **Corollary for `n = 18`.**  There is no odd set of `23` points; equivalently every word of
weight `24` in the extended binary code is an even set. -/
theorem no_odd_set_23 (pl : ProjectivePlane P L 18) (T : Finset P) (hT : pl.IsOddSet T)
    (hc : T.card = 23) : False :=
  no_odd_set (by norm_num) T hT hc

/-! ### The case `n = 16` -/

section Sixteen

variable {pl : ProjectivePlane P L 16}

/-- For `n = 16`, an odd set of `21` points meets every line in `1` or `5` points. -/
lemma meet_one_or_five {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = 21) (ℓ : L) :
    pl.meet T ℓ = 1 ∨ pl.meet T ℓ = 5 := by
  have hq := sum_quadratic (pl := pl) T hc
  have hnp : ∀ m ∈ (univ : Finset L), ((pl.meet T m : ℤ) - 1) * ((pl.meet T m : ℤ) - 5) ≤ 0 := by
    intro m _
    rcases meet_mem hT hc (by norm_num) m with h | h | h <;> rw [h] <;> norm_num
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp (by rw [hq]; norm_num) ℓ (mem_univ _)
  rcases meet_mem hT hc (by norm_num) ℓ with h | h | h
  · exact Or.inl h
  · rw [h] at hzero; norm_num at hzero
  · exact Or.inr h

/-- If all values on `s` are `1` or `5`, then `∑_s f = |s| + 4 · #{f = 5}`. -/
lemma sum_one_five {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, f i = 1 ∨ f i = 5) :
    ∑ i ∈ s, f i = s.card + 4 * (s.filter fun i => f i = 5).card := by
  rw [Finset.card_filter, Finset.mul_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases h i hi with h' | h' <;> simp [h']

/-- The `5`-lines of an odd `21`-set in a plane of order `16`. -/
noncomputable abbrev fiveLines (T : Finset P) : Finset L := univ.filter fun ℓ => pl.meet T ℓ = 5

lemma card_fiveLines {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = 21) :
    (fiveLines (pl := pl) T).card = 21 := by
  unfold fiveLines
  have h1 := pl.sum_meet T
  rw [sum_one_five _ _ fun ℓ _ => meet_one_or_five hT hc ℓ, card_univ, pl.card_lines, hc] at h1
  omega

/-- Through a point of `T` there are exactly `5` lines meeting `T` in `5` points. -/
lemma card_fiveLines_through {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = 21) {x : P}
    (hx : x ∈ T) : ((pl.pencil x).filter fun ℓ => pl.meet T ℓ = 5).card = 5 := by
  have hs : ∑ ℓ ∈ pl.pencil x, pl.meet T ℓ = _ := pl.sum_meet_pencil T x
  rw [if_pos hx, hc, sum_one_five _ _ fun ℓ _ => meet_one_or_five hT hc ℓ, pl.card_pencil] at hs
  omega

/-- Through a point outside `T` there is at most one line meeting `T` in `5` points. -/
lemma card_fiveLines_through_out {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = 21) {x : P}
    (hx : x ∉ T) : ((pl.pencil x).filter fun ℓ => pl.meet T ℓ = 5).card = 1 := by
  have hs : ∑ ℓ ∈ pl.pencil x, pl.meet T ℓ = _ := pl.sum_meet_pencil T x
  rw [if_neg hx, hc, sum_one_five _ _ fun ℓ _ => meet_one_or_five hT hc ℓ, pl.card_pencil] at hs
  omega

lemma card_subtype_filter {α : Type*} [Fintype α] (s : Finset α) (p : α → Prop) :
    (univ.filter fun a : s => p a.1).card = (s.filter p).card := by
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha; exact mem_filter.mpr ⟨a.2, ha⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb; rw [mem_filter] at hb; exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

/-- **Theorem `odd`, case `n = 16`.**  An odd set `T` of `21` points, with the lines meeting it in
`5` points, is a projective plane of order `4` (with the induced incidence). -/
theorem oddSetPlane {T : Finset P} (hT : pl.IsOddSet T) (hc : T.card = 21) :
    ∃ pl' : ProjectivePlane T {ℓ : L // pl.meet T ℓ = 5} 4,
      ∀ x ℓ, pl'.inc x ℓ ↔ pl.inc x.1 ℓ.1 := by
  refine ⟨⟨fun x ℓ => pl.inc x.val ℓ.val, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · intro x y hxy
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨ℓ, hℓ, huniq⟩ := pl.line_through x.1 y.1 hxy'
    have h5 : pl.meet T ℓ = 5 := by
      rcases meet_one_or_five hT hc ℓ with h | h
      · exfalso
        have h2 : ({x.1, y.1} : Finset P) ⊆ T.filter fun z => pl.inc z ℓ := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨x.2, hℓ.1⟩
          · exact mem_filter.mpr ⟨y.2, hℓ.2⟩
        have := Finset.card_le_card h2
        rw [Finset.card_pair hxy'] at this
        unfold meet at h; omega
      · exact h
    exact ⟨⟨ℓ, h5⟩, hℓ, fun m hm => Subtype.ext (huniq m.1 hm)⟩
  · intro ℓ m hlm
    have hlm' : ℓ.1 ≠ m.1 := fun h => hlm (Subtype.ext h)
    obtain ⟨x, hx, huniq⟩ := pl.point_on ℓ.1 m.1 hlm'
    have hxT : x ∈ T := by
      by_contra hxT
      have h1 := card_fiveLines_through_out hT hc hxT
      have hsub : ({ℓ.1, m.1} : Finset L) ⊆ (pl.pencil x).filter fun ℓ => pl.meet T ℓ = 5 := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · simp [hx.1, ℓ.2]
        · simp [hx.2, m.2]
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hlm'] at this
      omega
    exact ⟨⟨x, hxT⟩, hx, fun y hy => Subtype.ext (huniq y.1 hy)⟩
  · intro ℓ
    rw [card_subtype_filter T (fun x => pl.inc x ℓ.1)]
    exact ℓ.2
  · intro x
    have e2 := card_fiveLines_through hT hc x.2
    have e3 : (univ.filter fun a : {ℓ // pl.meet T ℓ = 5} => pl.inc x.1 a.1).card
        = ((pl.pencil x.1).filter fun ℓ => pl.meet T ℓ = 5).card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ⟨ha, a.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
        exact ⟨⟨b, hb.2⟩, by simp [hb.1], rfl⟩
    convert e3.trans e2
  · simp [hc]
  · rw [Fintype.card_subtype, card_fiveLines hT hc]; norm_num

/-- A *subplane of order `m`*: a set `T` of `m² + m + 1` points such that every line meeting `T` in
at least two points meets it in exactly `m + 1` points, and two such lines meet in a point
of `T`.  (Together with the joining line of two points of `T`, this is exactly the statement that
`T` with the lines meeting it in `≥ 2` points is a projective plane of order `m`.) -/
structure IsSubplane (pl : ProjectivePlane P L n) (T : Finset P) (m : ℕ) : Prop where
  card : T.card = m ^ 2 + m + 1
  line : ∀ ℓ, 2 ≤ pl.meet T ℓ → pl.meet T ℓ = m + 1
  meet_in : ∀ ℓ ℓ', ℓ ≠ ℓ' → 2 ≤ pl.meet T ℓ → 2 ≤ pl.meet T ℓ' →
    ∃ x ∈ T, pl.inc x ℓ ∧ pl.inc x ℓ'

/-- **Theorem `odd`, converse for `n = 16`.**  A subplane of order `4` meets every line in `1` or
`5` points; in particular it is an odd set of size `21`. -/
theorem IsSubplane.meet_one_or_five {T : Finset P} (hS : IsSubplane pl T 4) (ℓ : L) :
    pl.meet T ℓ = 1 ∨ pl.meet T ℓ = 5 := by
  have hval : ∀ k : L, pl.meet T k = 0 ∨ pl.meet T k = 1 ∨ pl.meet T k = 5 := by
    intro k
    by_cases h : 2 ≤ pl.meet T k
    · exact Or.inr (Or.inr (hS.line k h))
    · omega
  -- number of `5`-lines from the pair count
  have h2 := pl.sum_meet_sq T
  have h1 := pl.sum_meet T
  rw [hS.card] at h1 h2
  have hpair : ∑ k : L, (pl.meet T k ^ 2 - pl.meet T k)
      = 20 * (univ.filter fun k => pl.meet T k = 5).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hval k with h | h | h <;> simp [h]
  have hle : ∀ k : L, pl.meet T k ≤ pl.meet T k ^ 2 := fun k => Nat.le_self_pow (by norm_num) _
  have hsub : ∑ k : L, (pl.meet T k ^ 2 - pl.meet T k)
      = ∑ k : L, pl.meet T k ^ 2 - ∑ k : L, pl.meet T k :=
    (Finset.sum_tsub_distrib _ fun k _ => hle k)
  rw [hsub, h1, h2] at hpair
  have h21 : (univ.filter fun k => pl.meet T k = 5).card = 21 := by omega
  rcases hval ℓ with h0 | h | h
  · exfalso
    -- each `5`-line meets `ℓ` in a point outside `T`; distinct `5`-lines give distinct points
    obtain ⟨x0⟩ : Nonempty P := by
      have : 0 < Fintype.card P := by rw [pl.card_points]; omega
      exact Fintype.card_pos_iff.mp this
    have hne : ∀ k, pl.meet T k = 5 → k ≠ ℓ := by rintro k hk rfl; omega
    let f : L → P := fun k => if h : k ≠ ℓ then (pl.point_on k ℓ h).exists.choose else x0
    have hf : ∀ k, pl.meet T k = 5 → pl.inc (f k) k ∧ pl.inc (f k) ℓ := by
      intro k hk
      simp only [f, dif_pos (hne k hk)]
      exact (pl.point_on k ℓ (hne k hk)).exists.choose_spec
    have hfT : ∀ k, pl.meet T k = 5 → f k ∉ T := by
      intro k hk hT
      have : f k ∈ T.filter fun z => pl.inc z ℓ := mem_filter.mpr ⟨hT, (hf k hk).2⟩
      unfold meet at h0
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this; simp at this
    have hinj : Set.InjOn f (univ.filter fun k => pl.meet T k = 5 : Finset L) := by
      intro k hk k' hk' hkk'
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
      by_contra hne'
      obtain ⟨x, hxT, hx, hx'⟩ := hS.meet_in k k' hne' (by omega) (by omega)
      obtain ⟨p, -, hp⟩ := pl.point_on k k' hne'
      have e1 := hp x ⟨hx, hx'⟩
      have e2 := hp (f k) ⟨(hf k hk).1, hkk' ▸ (hf k' hk').1⟩
      exact hfT k hk (e2 ▸ e1 ▸ hxT)
    have hmaps : ∀ k ∈ (univ.filter fun k => pl.meet T k = 5 : Finset L),
        f k ∈ (univ.filter fun x => pl.inc x ℓ : Finset P) := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact (hf k hk).2
    have := Finset.card_le_card_of_injOn f hmaps hinj
    rw [h21, pl.card_on_line] at this
    omega
  · exact Or.inl h
  · exact Or.inr h

theorem IsSubplane.isOddSet {T : Finset P} (hS : IsSubplane pl T 4) : pl.IsOddSet T := by
  intro ℓ
  rcases hS.meet_one_or_five ℓ with h | h <;> rw [h] <;> decide

end Sixteen

end ProjectivePlane

end Plane18
