import Mathlib
import Plane18.Reduction

/-!
# K17: `Star θ` from complete row lists

The computer part of the order-17 case is `SearchOnReps R` (`Symmetry.lean`): `(⋆_θ)` for each of the
`58161` representatives `θ`, and coverage of all normalised orthomorphisms by `R`. This file reduces
`Star θ` (`Reduction.lean`) to two finite facts about lists of functions, the form used by the
production search (`fast4.cpp`, "buckets"):

* completeness: `L c` contains every row `g` with `g 1 = c` (to be supplied by a verified generator);
* the pairwise check: for every `g ∈ L 0` there is `c` in a fixed list of nonzero columns such that no
  `h ∈ L c` is compatible with `g` (in the run of the paper `c ∈ {1, 2, 3}` always suffices).

The parameters `u^1, u^2` of a row are determined by the row (`uOf_eq`), so the check needs only the
functions. `compatB` decides `Compat` exactly; a faster necessary test can replace it later
(`star_of_lists'`).
-/

namespace Plane18.Cert.K17

open Plane18

/-- The elements of `ℤ/17` as a list. -/
def allZ : List (ZMod 17) := List.finRange 17

theorem mem_allZ (z : ZMod 17) : z ∈ allZ := List.mem_finRange z

theorem allZ_nodup : allZ.Nodup := List.nodup_finRange 17

/-- The value missed by `x ↦ x - φ (g x)` on `x ≠ 0` (the first one, `0` if there is none). -/
def uOf (φ g : ZMod 17 → ZMod 17) : ZMod 17 :=
  match allZ.filter (fun z => allZ.all fun x => x == 0 || x - φ (g x) != z) with
  | z :: _ => z
  | [] => 0

/-- `u` in `RInj φ g u` is determined by `φ` and `g`. -/
theorem uOf_eq {φ g : ZMod 17 → ZMod 17} {u : ZMod 17} (h : RInj φ g u) : uOf φ g = u := by
  have key : ∀ z, z ∈ allZ.filter (fun z => allZ.all fun x => x == 0 || x - φ (g x) != z) ↔
      z = u := by
    intro z
    simp only [List.mem_filter, mem_allZ, true_and, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    constructor
    · intro hz
      by_contra hne
      obtain ⟨x, hx0, hx⟩ := (h.2 z).1 hne
      rcases hz x trivial with h0 | h1
      · exact hx0 h0
      · exact h1 hx
    · rintro rfl x _
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        intro hx
        exact (h.2 _).2 ⟨x, hx0, hx⟩ rfl
  unfold uOf
  split
  · rename_i z t hzt
    have : z ∈ allZ.filter (fun z => allZ.all fun x => x == 0 || x - φ (g x) != z) := by
      rw [hzt]; exact List.mem_cons_self
    exact (key z).1 this
  · rename_i hnil
    have : u ∈ allZ.filter (fun z => allZ.all fun x => x == 0 || x - φ (g x) != z) := (key u).2 rfl
    rw [hnil] at this
    simp at this

/-- `y ∈ g` and `y' ∈ h` lie in the same column (both nonzero). -/
def matched (g h : ZMod 17 → ZMod 17) (y y' : ZMod 17) : Bool :=
  y != 0 && y' != 0 && g y == h y'

/-- Test of compatibility of two rows (all four clauses of `Compat`, clause (3) as existence and
uniqueness of the matched pair with difference `X`), with the parameters computed from the rows. -/
def compatB (θ g h : ZMod 17 → ZMod 17) : Bool :=
  let d1 := uOf id g - uOf id h
  let d2 := uOf θ g - uOf θ h
  (d1 != 0 && d2 != 0 && d1 != d2) &&
  allZ.all (fun y => allZ.all fun y' =>
    !matched g h y y' || (y - y' != 0 && y - y' != d1 && y - y' != d2)) &&
  allZ.all (fun X => X == 0 || X == d1 || X == d2 ||
    (allZ.any (fun y => matched g h y (y - X)) &&
      allZ.all (fun y => allZ.all fun z =>
        !(matched g h y (y - X) && matched g h z (z - X)) || y == z))) &&
  allZ.all (fun x => allZ.all fun y => g x == g y || allZ.all fun x' => allZ.all fun y' =>
    !(x != 0 && y != 0 && x' != 0 && y' != 0 && h x' == g x && h y' == g y) || y - x != y' - x')

theorem matched_eq_true {g h : ZMod 17 → ZMod 17} {y y' : ZMod 17} :
    matched g h y y' = true ↔ y ≠ 0 ∧ y' ≠ 0 ∧ g y = h y' := by
  simp [matched, and_assoc]

theorem compatB_of_compat' {θ g h : ZMod 17 → ZMod 17}
    (hc : Compat g h (uOf id g) (uOf θ g) (uOf id h) (uOf θ h)) : compatB θ g h = true := by
  obtain ⟨⟨h1, h2, h3⟩, hB, hX, hD⟩ := hc
  unfold compatB
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨fun h => h1 h.symm, fun h => h2 h.symm⟩, h3⟩
  · intro y _ y' _
    rcases Bool.eq_false_or_eq_true (matched g h y y') with hb | hb
    · obtain ⟨a, b, c⟩ := hB y y' (matched_eq_true.1 hb).1 (matched_eq_true.1 hb).2.1
        (matched_eq_true.1 hb).2.2
      simp [hb, a, b, c]
    · simp [hb]
  · intro X _
    by_cases hX0 : X = 0
    · simp [hX0]
    by_cases hX1 : X = uOf id g - uOf id h
    · simp [hX1]
    by_cases hX2 : X = uOf θ g - uOf θ h
    · simp [hX2]
    obtain ⟨⟨y, y'⟩, ⟨hy, hy', hgy, hd⟩, huniq⟩ := hX X hX0 hX1 hX2
    have hy'eq : y' = y - X := by rw [← hd]; ring
    subst hy'eq
    have e : (allZ.any fun y => matched g h y (y - X)) = true :=
      List.any_eq_true.2 ⟨y, mem_allZ y, matched_eq_true.2 ⟨hy, hy', hgy⟩⟩
    have u : (allZ.all fun a => allZ.all fun b =>
        !(matched g h a (a - X) && matched g h b (b - X)) || a == b) = true := by
      simp only [List.all_eq_true]
      intro a _ b _
      rcases Bool.eq_false_or_eq_true (matched g h a (a - X)) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (matched g h b (b - X)) with hb | hb <;> simp only [ha, hb,
          Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_or,
          Bool.true_or, beq_iff_eq]
      obtain ⟨a1, a2, a3⟩ := matched_eq_true.1 ha
      obtain ⟨b1, b2, b3⟩ := matched_eq_true.1 hb
      have ea := huniq (a, a - X) ⟨a1, a2, a3, by ring⟩
      have eb := huniq (b, b - X) ⟨b1, b2, b3, by ring⟩
      exact (Prod.ext_iff.mp (ea.trans eb.symm)).1
    have b0 : (X == 0) = false := by simpa using hX0
    have b1 : (X == uOf id g - uOf id h) = false := by simpa using hX1
    have b2 : (X == uOf θ g - uOf θ h) = false := by simpa using hX2
    rw [b0, b1, b2, e, u]
    rfl
  · intro x _ y _
    by_cases hxy : g x = g y
    · simp [hxy]
    have hxy' : (g x == g y) = false := by simpa using hxy
    rw [hxy', Bool.false_or, List.all_eq_true]
    intro x' _
    rw [List.all_eq_true]
    intro y' _
    rcases Bool.eq_false_or_eq_true
      (x != 0 && y != 0 && x' != 0 && y' != 0 && h x' == g x && h y' == g y) with hb | hb
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := hb
      have := hD (g x) (g y) hxy x y x' y' a b c d rfl rfl e f
      simp [a, b, c, d, e, f, this]
    · simp [hb]

/-- **Reduction to lists, with any necessary test.** `test g h = false` must exclude compatibility
of two rows `g, h` (with any parameters). If every row with `g 1 = c` lies in `L c`, and every
`g ∈ L 0` has a column `c ∈ cs` (nonzero) against all of whose partners the test fails, then
`(⋆_θ)` holds. -/
theorem star_of_lists' (θ : ZMod 17 → ZMod 17) (L : ZMod 17 → List (ZMod 17 → ZMod 17))
    (test : (ZMod 17 → ZMod 17) → (ZMod 17 → ZMod 17) → Bool)
    (htest : ∀ g h u1 u2 u1' u2', IsRow θ g u1 u2 → IsRow θ h u1' u2' →
      Compat g h u1 u2 u1' u2' → test g h = true)
    (hL : ∀ c g u1 u2, IsRow θ g u1 u2 → g 1 = c → g ∈ L c)
    (cs : List (ZMod 17)) (hcs : ∀ c ∈ cs, c ≠ 0)
    (hchk : (L 0).all (fun g => cs.any fun c => (L c).all fun h => !test g h) = true) :
    Star θ := by
  intro g u1 u2 hg hg1
  have hmem := hL 0 g u1 u2 hg hg1
  simp only [List.all_eq_true, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hchk
  obtain ⟨c, hc, hall⟩ := hchk g hmem
  refine ⟨c, hcs c hc, ?_⟩
  intro h u1' u2' hh hh1 hcomp
  have := hall h (hL c h u1' u2' hh hh1)
  rw [htest g h u1 u2 u1' u2' hg hh hcomp] at this
  exact Bool.false_ne_true this.symm

/-- `compatB` is a valid test. -/
theorem compatB_of_compat {θ g h : ZMod 17 → ZMod 17} {u1 u2 u1' u2' : ZMod 17}
    (hg : IsRow θ g u1 u2) (hh : IsRow θ h u1' u2') (hc : Compat g h u1 u2 u1' u2') :
    compatB θ g h = true := by
  apply compatB_of_compat'
  rw [uOf_eq hg.2.2.1, uOf_eq hg.2.2.2.1, uOf_eq hh.2.2.1, uOf_eq hh.2.2.2.1]
  exact hc

/-- **Reduction to lists** with the exact test `compatB`. -/
theorem star_of_lists (θ : ZMod 17 → ZMod 17) (L : ZMod 17 → List (ZMod 17 → ZMod 17))
    (hL : ∀ c g u1 u2, IsRow θ g u1 u2 → g 1 = c → g ∈ L c)
    (cs : List (ZMod 17)) (hcs : ∀ c ∈ cs, c ≠ 0)
    (hchk : (L 0).all (fun g => cs.any fun c => (L c).all fun h => !compatB θ g h) = true) :
    Star θ :=
  star_of_lists' θ L (compatB θ) (fun _ _ _ _ _ _ hg hh hc => compatB_of_compat hg hh hc)
    hL cs hcs hchk

end Plane18.Cert.K17
