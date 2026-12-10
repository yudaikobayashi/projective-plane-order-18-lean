import Mathlib

/-!
# Row types of order-19 lifts and the `[4, 3]` skeletons (paper, order-19 lift section)

Notes: `plane11-work/code18/theory/o19handQ/NOTES.md` §1, `theory/o19pair`; paper repo
`plane18-collineation-groups`, commit `66d7ee1` (rows of type `[4,3]`).

A row of a lift is a family of cells `D_j ⊆ ℤ_p` whose internal differences cover
`ℤ_p^×` exactly once (a *perfect difference family*, `IsPDF`).

* `sum_card_mul_pred`: for such a family `∑ |D_j| (|D_j| - 1) = p - 1` (ordered pairs of distinct
  elements of the cells biject with `ℤ_p^×` via `(x, y) ↦ x - y`).
* `mem_rowTypes_iff`: a multiset of sizes `k ≥ 2` has `∑ k (k - 1) = 18` iff it is one of
  `[4,3]`, `[3,3,3]`, `[4,2,2,2]`, `[3,3,2,2,2]`, `[3,2⁶]`, `[2⁹]` (`rowTypes`).
* **`rowType_nineteen`**: for `p = 19` the sizes `≥ 2` of the cells of a row form one of these
  six multisets (cells of size `0`, `1` contribute nothing).
* **`skel43_classify`** (the `[4,3]` skeletons): if the `12 + 6` differences of `{a₀,…,a₃}` and
  `{b₀,b₁,b₂}` are pairwise distinct (`Skel43`, i.e. they partition `ℤ₁₉^×`), then
  `{a₀,…,a₃} = a·{0,1,3,8} + b` for some `a ≠ 0`, and the differences of `{b₀,b₁,b₂}` lie in
  (hence, by counting, equal) a coset `c·C` of the cubic residues `C = {±1, ±7, ±8}`.
  The finite part (`skel43_normal`: `a₀ = 0`, `a₁ = 1`, `b₀ = 0`) is checked by `decide +kernel`;
  the reduction to it is an affine change of variables.

Not formalised: the counts `1008` / `56` / `6` of skeletons, the lemma that a `3`-cell in the
column of `A₄` is `±A₃ + t`, and the `3`-rank identity `e₀ = 2 + r_K + 18 r_χ`.
-/

open Finset

namespace Plane18.Order19

/-! ### The counting identity -/

/-- A *perfect difference family* in `ℤ_p`: every `d ≠ 0` is `x - y` for exactly one triple
`(j, x, y)` with `x, y ∈ D j`. -/
def IsPDF {ι : Type*} {p : ℕ} (D : ι → Finset (ZMod p)) : Prop :=
  ∀ d : ZMod p, d ≠ 0 →
    ∃! q : ι × ZMod p × ZMod p, q.2.1 ∈ D q.1 ∧ q.2.2 ∈ D q.1 ∧ q.2.1 - q.2.2 = d

theorem sum_card_mul_pred {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] {D : ι → Finset (ZMod p)}
    (hD : IsPDF D) : ∑ j, (D j).card * ((D j).card - 1) = p - 1 := by
  classical
  have h1 : ∑ j, (D j).card * ((D j).card - 1) =
      ((univ : Finset ι).sigma fun j => (D j).offDiag).card := by
    rw [card_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [offDiag_card, Nat.mul_sub_one]
  have h2 : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [h1, ← h2]
  refine card_bij (fun q _ => q.2.1 - q.2.2) ?_ ?_ ?_
  · rintro ⟨j, x, y⟩ hq
    simp only [mem_sigma, mem_univ, mem_offDiag, true_and] at hq
    simpa [sub_eq_zero] using hq.2.2
  · rintro ⟨j, x, y⟩ hq ⟨j', x', y'⟩ hq' he
    simp only [mem_sigma, mem_univ, mem_offDiag, true_and] at hq hq' he
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hq.2.2
    have := (hD _ hd).unique (y₁ := (j, x, y)) (y₂ := (j', x', y'))
      ⟨hq.1, hq.2.1, rfl⟩ ⟨hq'.1, hq'.2.1, he.symm⟩
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl
  · intro d hd
    have hd0 : d ≠ 0 := (mem_erase.mp hd).1
    obtain ⟨⟨j, x, y⟩, ⟨hx, hy, hxy⟩, -⟩ := hD d hd0
    refine ⟨⟨j, x, y⟩, ?_, hxy⟩
    simp only [mem_sigma, mem_univ, mem_offDiag, true_and]
    exact ⟨hx, hy, fun h => hd0 (by rw [← hxy, h, sub_self])⟩

/-! ### The arithmetic of `∑ k (k - 1) = 18` -/

/-- The six row types: sizes `≥ 2` of the cells of a row for `p = 19`. -/
def rowTypes : List (Multiset ℕ) :=
  [{4, 3}, {3, 3, 3}, {4, 2, 2, 2}, {3, 3, 2, 2, 2}, {3, 2, 2, 2, 2, 2, 2},
    {2, 2, 2, 2, 2, 2, 2, 2, 2}]

theorem mem_rowTypes_iff (s : Multiset ℕ) (h2 : ∀ k ∈ s, 2 ≤ k) :
    (s.map fun k => k * (k - 1)).sum = 18 ↔ s ∈ rowTypes := by
  constructor
  · intro hs
    have h4 : ∀ k ∈ s, k ≤ 4 := by
      intro k hk
      have hle : k * (k - 1) ≤ 18 :=
        hs ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun k => k * (k - 1)) hk)
      by_contra h
      have h5 : 5 ≤ k := by omega
      have := Nat.mul_le_mul h5 (Nat.sub_le_sub_right h5 1)
      omega
    have hrep : s = Multiset.replicate (s.count 2) 2 + Multiset.replicate (s.count 3) 3 +
        Multiset.replicate (s.count 4) 4 := by
      ext k
      simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases hk : k ∈ s
      · have := h2 k hk
        have := h4 k hk
        interval_cases k <;> simp
      · rw [Multiset.count_eq_zero.mpr hk]
        have hz : ∀ j, (if j = k then s.count j else 0) = 0 := by
          intro j
          split_ifs with h
          · subst h; exact Multiset.count_eq_zero.mpr hk
          · rfl
        rw [hz 2, hz 3, hz 4]
    generalize s.count 2 = a, s.count 3 = b, s.count 4 = c at hrep
    subst hrep
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, smul_eq_mul] at hs
    have hc : c ≤ 1 := by omega
    have hb : b ≤ 3 := by omega
    have ha : a ≤ 9 := by omega
    interval_cases c <;> interval_cases b <;> interval_cases a <;> (try omega) <;> decide
  · intro hs
    simp only [rowTypes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Row types for `p = 19`.** The sizes `≥ 2` of the cells of a perfect difference family in
`ℤ₁₉` form one of the six multisets of `rowTypes`. -/
theorem rowType_nineteen {ι : Type*} [Fintype ι] {D : ι → Finset (ZMod 19)} (hD : IsPDF D) :
    ((univ.val.map fun j => (D j).card).filter (2 ≤ ·)) ∈ rowTypes := by
  rw [← mem_rowTypes_iff _ (fun k hk => (Multiset.mem_filter.mp hk).2)]
  have hsum := sum_card_mul_pred hD
  have hm : (univ.val.map fun j => (D j).card * ((D j).card - 1)) =
      ((univ.val.map fun j => (D j).card).map fun k => k * (k - 1)) := by
    rw [Multiset.map_map]; rfl
  rw [sum_eq_multiset_sum, hm,
    ← Multiset.filter_add_not (2 ≤ ·) (univ.val.map fun j => (D j).card),
    Multiset.map_add, Multiset.sum_add] at hsum
  have h0 : (((univ.val.map fun j => (D j).card).filter (¬ 2 ≤ ·)).map
      fun k => k * (k - 1)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    have := (Multiset.mem_filter.mp hk).2
    interval_cases k <;> rfl
  rw [h0, add_zero] at hsum
  exact hsum

/-! ### The `[4, 3]` skeletons -/

/-- The `12` differences of `{a₀, a₁, a₂, a₃}`. -/
def diffs4 (a0 a1 a2 a3 : ZMod 19) : List (ZMod 19) :=
  [a1 - a0, a2 - a0, a3 - a0, a2 - a1, a3 - a1, a3 - a2,
    a0 - a1, a0 - a2, a0 - a3, a1 - a2, a1 - a3, a2 - a3]

/-- The `6` differences of `{b₀, b₁, b₂}`. -/
def diffs3 (b0 b1 b2 : ZMod 19) : List (ZMod 19) :=
  [b1 - b0, b2 - b0, b2 - b1, b0 - b1, b0 - b2, b1 - b2]

/-- A `[4, 3]` skeleton: the `18` differences are pairwise distinct. Since `d` and `-d` both
occur, none is `0`, so they are exactly the elements of `ℤ₁₉^×`, each once. -/
def Skel43 (a0 a1 a2 a3 b0 b1 b2 : ZMod 19) : Prop :=
  (diffs3 b0 b1 b2 ++ diffs4 a0 a1 a2 a3).Nodup

/-- The cubic residues `C = {±1, ±7, ±8}` mod `19`. -/
def cubic : List (ZMod 19) := [1, -1, 7, -7, 8, -8]

/-- The base `4`-set `{0, 1, 3, 8}`. -/
def base4 : List (ZMod 19) := [0, 1, 3, 8]

/-- The conclusion of the classification. -/
def Concl43 (a0 a1 a2 a3 b0 b1 b2 : ZMod 19) : Prop :=
  (∃ a b : ZMod 19, a ≠ 0 ∧ ∀ z ∈ [a0, a1, a2, a3], ∃ w ∈ base4, z = a * w + b) ∧
    (∃ c : ZMod 19, c ≠ 0 ∧ ∀ d ∈ diffs3 b0 b1 b2, ∃ w ∈ cubic, d = c * w)

/-- The normalised finite check (`a₀ = 0`, `a₁ = 1`, `b₀ = 0`), with the witnesses searched in
short lists: `b` an element of the `4`-set, `a = (z - b) w⁻¹` with `z` in the `4`-set and
`w ∈ {1, 3, 8}` (`3⁻¹ = 13`, `8⁻¹ = 12`), and `c = u w` with `w ∈ C`. Checked by the kernel. -/
theorem skel43_normal : ∀ x y : ZMod 19, (diffs4 0 1 x y).Nodup → ∀ u v : ZMod 19,
    (diffs3 0 u v ++ diffs4 0 1 x y).Nodup →
    (∃ b ∈ [0, 1, x, y], ∃ z ∈ [0, 1, x, y], ∃ w ∈ [1, 13, 12], (z - b) * w ≠ 0 ∧
        ∀ z' ∈ [0, 1, x, y], ∃ w' ∈ base4, z' = (z - b) * w * w' + b) ∧
      (∃ w ∈ cubic, u * w ≠ 0 ∧ ∀ d ∈ diffs3 0 u v, ∃ w' ∈ cubic, d = u * w * w') := by
  decide +kernel

theorem concl43_normal {x y u v : ZMod 19} (h : Skel43 0 1 x y 0 u v) :
    Concl43 0 1 x y 0 u v := by
  obtain ⟨⟨b, -, z, -, w, -, hw, hA⟩, ⟨w', -, hc, hB⟩⟩ :=
    skel43_normal x y (List.nodup_append.mp h).2.1 u v h
  exact ⟨⟨_, b, hw, hA⟩, ⟨_, hc, hB⟩⟩

/-- **The `[4, 3]` skeletons.** If the differences of `{a₀,…,a₃}` and `{b₀,b₁,b₂}` partition
`ℤ₁₉^×`, then the `4`-set is an affine image of `{0, 1, 3, 8}` and the differences of the
`3`-set lie in a coset `c·C` of the cubic residues (so equal it, both having `6` elements). -/
theorem skel43_classify {a0 a1 a2 a3 b0 b1 b2 : ZMod 19} (h : Skel43 a0 a1 a2 a3 b0 b1 b2) :
    Concl43 a0 a1 a2 a3 b0 b1 b2 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hne : a1 - a0 ≠ 0 := by
    intro h0
    have := List.nodup_append.mp h
    exact (List.nodup_cons.mp this.2.1).1 (by simp [sub_eq_zero.mp h0])
  set e := a1 - a0 with he
  set s := e⁻¹ with hs
  have hse : s * e = 1 := by rw [hs]; exact inv_mul_cancel₀ hne
  have hs0 : s ≠ 0 := inv_ne_zero hne
  have hA : diffs4 0 1 (s * (a2 - a0)) (s * (a3 - a0)) = (diffs4 a0 a1 a2 a3).map (s * ·) := by
    simp only [diffs4, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | linear_combination hse | linear_combination -hse | ring
  have hB : diffs3 0 (s * (b1 - b0)) (s * (b2 - b0)) = (diffs3 b0 b1 b2).map (s * ·) := by
    simp only [diffs3, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hN : Skel43 0 1 (s * (a2 - a0)) (s * (a3 - a0)) 0 (s * (b1 - b0)) (s * (b2 - b0)) := by
    unfold Skel43
    rw [hA, hB, ← List.map_append]
    exact h.map (mul_right_injective₀ hs0)
  obtain ⟨⟨a, b, ha, hab⟩, ⟨c, hc, hcd⟩⟩ := concl43_normal hN
  refine ⟨⟨e * a, a0 + e * b, mul_ne_zero hne ha, ?_⟩, ⟨e * c, mul_ne_zero hne hc, ?_⟩⟩
  · intro z hz
    have hz' : s * (z - a0) ∈ [0, 1, s * (a2 - a0), s * (a3 - a0)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · left; ring
      · right; left; rw [← he]; exact hse
      · right; right; left; rfl
      · right; right; right; rfl
    obtain ⟨w, hw, hzw⟩ := hab _ hz'
    refine ⟨w, hw, ?_⟩
    calc z = a0 + (s * e) * (z - a0) := by rw [hse]; ring
      _ = a0 + e * (s * (z - a0)) := by ring
      _ = e * a * w + (a0 + e * b) := by rw [hzw]; ring
  · intro d hd
    obtain ⟨w, hw, hdw⟩ := hcd (s * d) (hB ▸ List.mem_map_of_mem hd)
    refine ⟨w, hw, ?_⟩
    calc d = (e * s) * d := by rw [mul_comm e s, hse, one_mul]
      _ = e * (c * w) := by rw [mul_assoc, hdw]
      _ = e * c * w := by ring

end Plane18.Order19
