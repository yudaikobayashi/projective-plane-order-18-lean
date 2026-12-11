import Mathlib
import Plane18.Partial.Order19.Cubic

/-!
# Lemma R (rectangles of big cells, order-19 lifts)

Notes: `plane11-work/code18/theory/o19R1x/NOTES.md` §3 (statement, `[computed]`),
`theory/o19prop/NOTES.md` §4 (hand proof), `theory/lean19R/NOTES.md`.

A `2 × 2` rectangle of cells of a lift: `a = (i,j)`, `b = (i,j')`, `c = (i',j)`, `d = (i',j')`
with `|a| = |c| = 2`, `|b| = |d| = 3`. The pair conditions of the lift say that the cross
differences of the column pair `(j, j')`, i.e. `a - b` and `c - d`, are pairwise distinct
(`hcol`), and likewise those of the row pair `(i, i')`, `a - c` and `b - d` (`hrow`).

* **`lemmaR`**: if the differences of `a` and of `c` lie in the same cubic coset
  (`(a₁-a₀)⁶ = (c₁-c₀)⁶`), then `b` and `d` are not both equilateral triangles (all three
  differences of each in one coset). No disjointness of the cells and no `0 ∉ cell` is needed.

Proof: three independent translations (`a,b` vs `c,d`; `a,c` vs `b,d`; all) and a scaling keep
`hcol`, `hrow`; normalise `a = {0,1}`, `b ∋ 0`, `c ∋ 0`. An equilateral `{0,u,v}` has
`v ∈ {8u, 12u}` (`equi_normal`). The remaining finite check (`lemmaR_normal`, `u`, `g = c₁`,
the shape `w` of `d` and its translate `e`) is done by the kernel: the cross differences of the
row pair always collide.
-/

namespace Plane18.Order19

/-- The cross differences `x - y`, `x ∈ A`, `y ∈ B`. -/
def cross (A B : List (ZMod 19)) : List (ZMod 19) := A.flatMap fun x => B.map fun y => x - y

/-- An equilateral `{0, u, v}` (three differences in one coset) has `v = 8u` or `v = 12u`. -/
theorem equi_normal : ∀ u v : ZMod 19, u ≠ 0 → v ≠ 0 → v ≠ u → u ^ 6 = v ^ 6 →
    (v - u) ^ 6 = u ^ 6 → v = 8 * u ∨ v = 12 * u := by
  decide +kernel

/-- The normalised finite check (`a = {0,1}`, `b = {0,u,ku}`, `c = {0,g}`,
`d = {e, e+w, e+k'w}`). -/
theorem lemmaR_normal : ∀ u : ZMod 19, u ≠ 0 → ∀ k ∈ ([8, 12] : List (ZMod 19)),
    (cross [0, 1] [0, u, k * u]).Nodup → ∀ g : ZMod 19, g ^ 6 = 1 →
    (cross [0, 1] [0, g]).Nodup → ∀ w : ZMod 19, w ≠ 0 → ∀ k' ∈ ([8, 12] : List (ZMod 19)),
    (cross [0, g] [0, w, k' * w]).Nodup → (cross [0, u, k * u] [0, w, k' * w]).Nodup →
    ∀ e : ZMod 19, ∃ x ∈ cross [0, 1] [0, g], x ∈ cross [0, u, k * u] [e, e + w, e + k' * w] := by
  decide +kernel

lemma cross_shift (A B : List (ZMod 19)) (t : ZMod 19) :
    cross A (B.map (· + t)) = (cross A B).map (· - t) := by
  simp only [cross, List.map_flatMap, List.map_map, Function.comp_def, sub_add_eq_sub_sub]

/-- **Lemma R.** In a `2 × 2` rectangle with `2`-cells `a, c` (one column) and `3`-cells
`b, d`, whose column-pair and row-pair cross differences are each pairwise distinct: if the
differences of `a` and `c` lie in one cubic coset, `b` and `d` are not both equilateral. -/
theorem lemmaR {a0 a1 c0 c1 b0 b1 b2 d0 d1 d2 : ZMod 19}
    (hac : (a1 - a0) ^ 6 = (c1 - c0) ^ 6)
    (hb : (b1 - b0) ^ 6 = (b2 - b0) ^ 6 ∧ (b2 - b1) ^ 6 = (b1 - b0) ^ 6)
    (hd : (d1 - d0) ^ 6 = (d2 - d0) ^ 6 ∧ (d2 - d1) ^ 6 = (d1 - d0) ^ 6)
    (hcol : (cross [a0, a1] [b0, b1, b2] ++ cross [c0, c1] [d0, d1, d2]).Nodup)
    (hrow : (cross [a0, a1] [c0, c1] ++ cross [b0, b1, b2] [d0, d1, d2]).Nodup) : False := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  -- distinctness read off from the cross differences
  have hab := (List.nodup_append.mp hcol).1
  have hcd := (List.nodup_append.mp hcol).2.1
  simp only [cross, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hab hcd
  have ha : a1 - a0 ≠ 0 := fun h => hab.1.2.2.1 (by rw [sub_eq_zero.mp h])
  have hb1 : b1 - b0 ≠ 0 := fun h => hab.1.1 (by rw [sub_eq_zero.mp h])
  have hb2 : b2 - b0 ≠ 0 := fun h => hab.1.2.1 (by rw [sub_eq_zero.mp h])
  have hb12 : b2 - b0 ≠ b1 - b0 := fun h => hab.2.1.1 (by rw [sub_left_inj.mp h])
  have hd1 : d1 - d0 ≠ 0 := fun h => hcd.1.1 (by rw [sub_eq_zero.mp h])
  have hd2 : d2 - d0 ≠ 0 := fun h => hcd.1.2.1 (by rw [sub_eq_zero.mp h])
  have hd12 : d2 - d0 ≠ d1 - d0 := fun h => hcd.2.1.1 (by rw [sub_left_inj.mp h])
  -- the scaling
  set s := (a1 - a0)⁻¹ with hs
  have hs1 : s * (a1 - a0) = 1 := inv_mul_cancel₀ ha
  have hs0 : s ≠ 0 := inv_ne_zero ha
  set u := s * (b1 - b0) with hu
  set w := s * (d1 - d0) with hw
  set g := s * (c1 - c0) with hg
  set e := s * (d0 - b0 - c0 + a0) with he
  have hu0 : u ≠ 0 := mul_ne_zero hs0 hb1
  have hw0 : w ≠ 0 := mul_ne_zero hs0 hd1
  have hg6 : g ^ 6 = 1 := by
    rw [hg, mul_pow, ← hac, ← mul_pow, hs1, one_pow]
  -- shapes of `b` and `d`
  obtain ⟨k, hk, hbk⟩ : ∃ k ∈ ([8, 12] : List (ZMod 19)), s * (b2 - b0) = k * u := by
    have := equi_normal u (s * (b2 - b0)) hu0 (mul_ne_zero hs0 hb2)
      (fun h => hb12 (mul_left_cancel₀ hs0 h)) (by rw [hu, mul_pow, mul_pow, hb.1])
      (by rw [hu, ← mul_sub, mul_pow, mul_pow, sub_sub_sub_cancel_right, hb.2])
    rcases this with h | h
    · exact ⟨8, by simp, h⟩
    · exact ⟨12, by simp, h⟩
  obtain ⟨k', hk', hdk⟩ : ∃ k' ∈ ([8, 12] : List (ZMod 19)), s * (d2 - d0) = k' * w := by
    have := equi_normal w (s * (d2 - d0)) hw0 (mul_ne_zero hs0 hd2)
      (fun h => hd12 (mul_left_cancel₀ hs0 h)) (by rw [hw, mul_pow, mul_pow, hd.1])
      (by rw [hw, ← mul_sub, mul_pow, mul_pow, sub_sub_sub_cancel_right, hd.2])
    rcases this with h | h
    · exact ⟨8, by simp, h⟩
    · exact ⟨12, by simp, h⟩
  -- the normalised lists are images of the original ones under `z ↦ s (z - t)`
  have hmap : ∀ (t : ZMod 19) (l : List (ZMod 19)), l.Nodup → (l.map fun z => s * (z - t)).Nodup :=
    fun t l hl => hl.map fun x y h => by
      have := mul_left_cancel₀ hs0 h; simpa using this
  have Ecol : cross [0, 1] [0, u, k * u] ++ cross [0, g] [e, e + w, e + k' * w] =
      (cross [a0, a1] [b0, b1, b2] ++ cross [c0, c1] [d0, d1, d2]).map
        fun z => s * (z - (a0 - b0)) := by
    rw [← hbk]
    have h1 : e + w = s * (d1 - b0 - c0 + a0) := by rw [he, hw]; ring
    have h2 : e + k' * w = s * (d2 - b0 - c0 + a0) := by rw [← hdk, he]; ring
    have h3 : (1 : ZMod 19) = s * (a1 - a0) := hs1.symm
    rw [h1, h2, h3]
    simp only [cross, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true, hu, hg, he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have Erow : cross [0, 1] [0, g] ++ cross [0, u, k * u] [e, e + w, e + k' * w] =
      (cross [a0, a1] [c0, c1] ++ cross [b0, b1, b2] [d0, d1, d2]).map
        fun z => s * (z - (a0 - c0)) := by
    rw [← hbk]
    have h1 : e + w = s * (d1 - b0 - c0 + a0) := by rw [he, hw]; ring
    have h2 : e + k' * w = s * (d2 - b0 - c0 + a0) := by rw [← hdk, he]; ring
    have h3 : (1 : ZMod 19) = s * (a1 - a0) := hs1.symm
    rw [h1, h2, h3]
    simp only [cross, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true, hu, hg, he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have Ncol := Ecol ▸ hmap _ _ hcol
  have Nrow := Erow ▸ hmap _ _ hrow
  -- the `e`-free premises
  have P1 := (List.nodup_append.mp Ncol).1
  have P2 := (List.nodup_append.mp Nrow).1
  have P3 : (cross [0, g] [0, w, k' * w]).Nodup := by
    have := (List.nodup_append.mp Ncol).2.1
    rw [show [e, e + w, e + k' * w] = [0, w, k' * w].map (· + e) by simp [add_comm],
      cross_shift] at this
    exact this.of_map _
  have P4 : (cross [0, u, k * u] [0, w, k' * w]).Nodup := by
    have := (List.nodup_append.mp Nrow).2.1
    rw [show [e, e + w, e + k' * w] = [0, w, k' * w].map (· + e) by simp [add_comm],
      cross_shift] at this
    exact this.of_map _
  obtain ⟨x, hx, hx'⟩ := lemmaR_normal u hu0 k hk P1 g hg6 P2 w hw0 k' hk' P3 P4 e
  exact (List.nodup_append.mp Nrow).2.2 x hx x hx' rfl

end Plane18.Order19
