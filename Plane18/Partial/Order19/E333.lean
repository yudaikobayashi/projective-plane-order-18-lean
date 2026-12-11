import Mathlib
import Plane18.Partial.Order19.Cubic

/-!
# Lines of type `[3, 3, 3]` (Lemma E333)

Notes: `plane11-work/code18/theory/o19Ehand/NOTES.md` (hand proof via the additive triple
system on `ℤ₉ = log(ℤ₁₉^× / ±1)`), `theory/o19cubic/NOTES.md` §2.

* **`e333`**: if the `18` differences of three `3`-sets `{x₀,x₁,x₂}`, `{y₀,y₁,y₂}`, `{z₀,z₁,z₂}`
  are pairwise distinct (so they partition `ℤ₁₉^×`: a line of type `[3,3,3]`), then either every
  `3`-set is equilateral (its three differences lie in one cubic coset, read off from `d⁶`) and the
  three cosets are distinct, or every `3`-set has its three differences in three distinct cosets
  (profile `(1,1,1)`). The oriented profiles of Lemma T never occur.
  The finite part (`e333_check`: `x₀ = y₀ = z₀ = 0`, `x₁ = 1`, the third `3`-set searched among
  the `6` free differences) is checked by `decide +kernel`;
  the reduction is a translation of each `3`-set and one common scaling (which multiplies every
  `d⁶` by the same nonzero factor).
-/

namespace Plane18.Order19

/-- The conclusion of E333 for the coset labels (`d⁶`) of the three differences of each of the
three `3`-sets. -/
def Concl333 (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ZMod 19) : Prop :=
  (a1 = b1 ∧ b1 = c1 ∧ a2 = b2 ∧ b2 = c2 ∧ a3 = b3 ∧ b3 = c3 ∧ a1 ≠ a2 ∧ a2 ≠ a3 ∧ a3 ≠ a1) ∨
    (a1 ≠ b1 ∧ b1 ≠ c1 ∧ c1 ≠ a1 ∧ a2 ≠ b2 ∧ b2 ≠ c2 ∧ c2 ≠ a2 ∧
      a3 ≠ b3 ∧ b3 ≠ c3 ∧ c3 ≠ a3)

instance (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ZMod 19) :
    Decidable (Concl333 a1 b1 c1 a2 b2 c2 a3 b3 c3) := by
  unfold Concl333; infer_instance

/-- All elements of `ℤ₁₉`, as a list. -/
def allZ19 : List (ZMod 19) := (List.range 19).map (fun n => (n : ZMod 19))

theorem mem_allZ19 : ∀ z : ZMod 19, z ∈ allZ19 := by decide

/-- The nonzero elements not in `L`. -/
def complZ19 (L : List (ZMod 19)) : List (ZMod 19) :=
  allZ19.filter (fun z => decide (z ≠ 0 ∧ z ∉ L))

/-- The kernel check for fixed first two `3`-sets `{0, 1, x}`, `{0, u, v}`: the third `3`-set
`{0, s, s + w}` is searched only with `s, w` among the `6` differences left free by the first two
(instead of all of `ℤ₁₉²`). -/
def chk333 (x u v : ZMod 19) : Bool :=
  (complZ19 (diffs3 0 u v ++ diffs3 0 1 x)).all fun s =>
    (complZ19 (diffs3 0 u v ++ diffs3 0 1 x)).all fun w =>
      !decide (diffs3 0 s (s + w) ++ (diffs3 0 u v ++ diffs3 0 1 x)).Nodup ||
        decide (Concl333 ((1 - 0) ^ 6) ((x - 1) ^ 6) ((0 - x) ^ 6) ((u - 0) ^ 6) ((v - u) ^ 6)
          ((0 - v) ^ 6) ((s - 0) ^ 6) ((s + w - s) ^ 6) ((0 - (s + w)) ^ 6))

theorem e333_check : ∀ x : ZMod 19, (diffs3 0 1 x).Nodup → ∀ u v : ZMod 19,
    (diffs3 0 u v ++ diffs3 0 1 x).Nodup → chk333 x u v = true := by
  decide +kernel

theorem not_mem_of_nodup_append {a : ZMod 19} {l1 l2 : List (ZMod 19)} (h : (l1 ++ l2).Nodup)
    (ha : a ∈ l1) : a ∉ l2 :=
  fun hb => List.disjoint_of_nodup_append h ha hb

theorem ne_zero_of_nodup {a b : ZMod 19} {l : List (ZMod 19)} (h : (a :: l).Nodup)
    (hb : b ∈ l) (hab : b = -a) : a ≠ 0 := by
  intro h0
  exact (List.nodup_cons.mp h).1 (by rw [show a = b by rw [hab, h0]; simp]; exact hb)

theorem e333_normal : ∀ x : ZMod 19, (diffs3 0 1 x).Nodup → ∀ u v : ZMod 19,
    (diffs3 0 u v ++ diffs3 0 1 x).Nodup → ∀ s t : ZMod 19,
    (diffs3 0 s t ++ (diffs3 0 u v ++ diffs3 0 1 x)).Nodup →
    Concl333 ((1 - 0) ^ 6) ((x - 1) ^ 6) ((0 - x) ^ 6) ((u - 0) ^ 6) ((v - u) ^ 6) ((0 - v) ^ 6)
      ((s - 0) ^ 6) ((t - s) ^ 6) ((0 - t) ^ 6) := by
  intro x hx u v huv s t h
  have h3 : (diffs3 0 s t).Nodup := (List.nodup_append.mp h).1
  have hs : s ∈ complZ19 (diffs3 0 u v ++ diffs3 0 1 x) := by
    refine List.mem_filter.mpr ⟨mem_allZ19 s, decide_eq_true ⟨?_, ?_⟩⟩
    · have := ne_zero_of_nodup (a := s - 0) (b := 0 - s) h3 (by simp) (by ring)
      simpa using this
    · have := not_mem_of_nodup_append (a := s - 0) h (by simp [diffs3])
      simpa using this
  have hw : t - s ∈ complZ19 (diffs3 0 u v ++ diffs3 0 1 x) := by
    refine List.mem_filter.mpr ⟨mem_allZ19 _, decide_eq_true ⟨?_, ?_⟩⟩
    · have h3' := (List.nodup_cons.mp (List.nodup_cons.mp h3).2).2
      exact ne_zero_of_nodup h3' (b := s - t) (by simp) (by ring)
    · exact not_mem_of_nodup_append (a := t - s) h (by simp [diffs3])
  have ht : t = s + (t - s) := by ring
  have hc := e333_check x hx u v huv
  simp only [chk333, List.all_eq_true] at hc
  have := hc s hs (t - s) hw
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd (by rw [← ht]; exact h) h1
  · rwa [← ht] at h1

theorem concl333_scale {k : ZMod 19} (hk : k ≠ 0) {a1 b1 c1 a2 b2 c2 a3 b3 c3 : ZMod 19}
    (h : Concl333 (k * a1) (k * b1) (k * c1) (k * a2) (k * b2) (k * c2) (k * a3) (k * b3)
      (k * c3)) : Concl333 a1 b1 c1 a2 b2 c2 a3 b3 c3 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  simpa only [Concl333, ne_eq, mul_right_inj' hk] using h

theorem diffs3_norm (s b0 b1 b2 : ZMod 19) :
    diffs3 0 (s * (b1 - b0)) (s * (b2 - b0)) = (diffs3 b0 b1 b2).map (s * ·) := by
  simp only [diffs3, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem tri6_norm (s b0 b1 b2 : ZMod 19) :
    (s * (b1 - b0) - 0) ^ 6 = s ^ 6 * (b1 - b0) ^ 6 ∧
      (s * (b2 - b0) - s * (b1 - b0)) ^ 6 = s ^ 6 * (b2 - b1) ^ 6 ∧
      (0 - s * (b2 - b0)) ^ 6 = s ^ 6 * (b0 - b2) ^ 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Lemma E333** (lines of type `[3,3,3]`). If the differences of three `3`-sets partition
`ℤ₁₉^×`, then either all three are equilateral with three distinct cubic cosets, or all three
have their differences in three distinct cosets. (The coset of `d ≠ 0` is `d⁶ ∈ {1, 7, 11}`.) -/
theorem e333 {x0 x1 x2 y0 y1 y2 z0 z1 z2 : ZMod 19}
    (h : (diffs3 z0 z1 z2 ++ (diffs3 y0 y1 y2 ++ diffs3 x0 x1 x2)).Nodup) :
    Concl333 ((x1 - x0) ^ 6) ((x2 - x1) ^ 6) ((x0 - x2) ^ 6) ((y1 - y0) ^ 6) ((y2 - y1) ^ 6)
      ((y0 - y2) ^ 6) ((z1 - z0) ^ 6) ((z2 - z1) ^ 6) ((z0 - z2) ^ 6) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hx : (diffs3 x0 x1 x2).Nodup := (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.1
  have hne : x1 - x0 ≠ 0 := by
    intro h0
    have h1 : x1 - x0 = x0 - x1 := by linear_combination 2 * h0
    have := (List.nodup_cons.mp hx).1
    exact this (by simp [h1])
  set s := (x1 - x0)⁻¹ with hs
  have hs1 : s * (x1 - x0) = 1 := inv_mul_cancel₀ hne
  have hs0 : s ≠ 0 := inv_ne_zero hne
  have hX := diffs3_norm s x0 x1 x2
  rw [hs1] at hX
  have hN : (diffs3 0 (s * (z1 - z0)) (s * (z2 - z0)) ++
      (diffs3 0 (s * (y1 - y0)) (s * (y2 - y0)) ++ diffs3 0 1 (s * (x2 - x0)))).Nodup := by
    rw [hX, diffs3_norm, diffs3_norm, ← List.map_append, ← List.map_append]
    exact h.map (mul_right_injective₀ hs0)
  have hN1 := (List.nodup_append.mp hN).2.1
  have := e333_normal _ (List.nodup_append.mp hN1).2.1 _ _ hN1 _ _ hN
  obtain ⟨y1', y2', y3'⟩ := tri6_norm s y0 y1 y2
  obtain ⟨z1', z2', z3'⟩ := tri6_norm s z0 z1 z2
  obtain ⟨x1', x2', x3'⟩ := tri6_norm s x0 x1 x2
  rw [hs1] at x1' x2'
  rw [x1', x2', x3', y1', y2', y3', z1', z2', z3'] at this
  exact concl333_scale (pow_ne_zero 6 hs0) this

end Plane18.Order19
