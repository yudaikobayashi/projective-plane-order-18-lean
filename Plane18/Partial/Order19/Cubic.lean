import Mathlib
import Plane18.Partial.Order19.RowTypes

/-!
# Cubic residue classes of `ℤ₁₉^×` and the triangle orientation (Lemma T)

Notes: `plane11-work/code18/theory/o19cubic/NOTES.md` §2 (Lemma T), `theory/lean19R/NOTES.md`.

The cubic residues `C = {±1, ±7, ±8}` form the subgroup of index `3` of `ℤ₁₉^×`; its cosets are
`C`, `2C`, `4C`. The coset of `x ≠ 0` is read off from `x ^ 6 ∈ {1, 7, 11}`
(`1 ↔ C`, `7 = 2⁶ ↔ 2C`, `11 = 4⁶ ↔ 4C`): `pow_six_eq_iff` (`x⁶ = y⁶ ↔ x ∈ y·C`).

* **`lemmaT`** (triangle orientation): let `{x, y, z}` be a `3`-set whose three `±`-difference
  classes are distinct (`(diffs3 x y z).Nodup`). Then the cosets of the three differences are all
  equal, or all distinct, or two of them are a coset `X` and the third is `X·4C` (never `X·2C`).
  Proof: translate to `x = 0` and check the `19²` cases by the kernel.
-/

namespace Plane18.Order19

/-- `x⁶` determines the cubic coset: `x⁶ = y⁶ ↔ x = c y` for some `c ∈ C` (`y ≠ 0`). -/
theorem pow_six_eq_iff : ∀ x y : ZMod 19, y ≠ 0 → (x ^ 6 = y ^ 6 ↔ ∃ c ∈ cubic, x = c * y) := by
  decide +kernel

/-- The values of `x⁶` for `x ≠ 0`: `1` (on `C`), `7 = 2⁶` (on `2C`), `11 = 4⁶` (on `4C`). -/
theorem pow_six_mem : ∀ x : ZMod 19, x ≠ 0 → x ^ 6 = 1 ∨ x ^ 6 = 7 ∨ x ^ 6 = 11 := by
  decide +kernel

theorem four_pow_six : (4 : ZMod 19) ^ 6 = 11 := by decide

/-- The conclusion of Lemma T for the coset labels `A, B, C` of the three differences. -/
def TriConcl (A B C : ZMod 19) : Prop :=
  (A = B ∧ B = C) ∨ (A ≠ B ∧ B ≠ C ∧ C ≠ A) ∨
    (A = B ∧ C = 11 * A) ∨ (B = C ∧ A = 11 * B) ∨ (C = A ∧ B = 11 * C)

instance (A B C : ZMod 19) : Decidable (TriConcl A B C) := by unfold TriConcl; infer_instance

theorem lemmaT_normal : ∀ y z : ZMod 19, (diffs3 0 y z).Nodup →
    TriConcl ((y - 0) ^ 6) ((z - y) ^ 6) ((0 - z) ^ 6) := by
  decide +kernel

/-- **Lemma T** (triangle orientation in the cubic cosets of `ℤ₁₉^×`). If the three
`±`-difference classes of `{x, y, z}` are distinct, the cosets `A = (y-x)⁶`, `B = (z-y)⁶`,
`C = (x-z)⁶` are all equal, or pairwise distinct, or two equal `X` and the third is `X·4C`
(`11 = 4⁶`). -/
theorem lemmaT {x y z : ZMod 19} (h : (diffs3 x y z).Nodup) :
    TriConcl ((y - x) ^ 6) ((z - y) ^ 6) ((x - z) ^ 6) := by
  have e : diffs3 0 (y - x) (z - x) = diffs3 x y z := by
    simp only [diffs3, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have := lemmaT_normal (y - x) (z - x) (e ▸ h)
  have h1 : (y - x - 0) = y - x := by ring
  have h2 : (z - x - (y - x)) = z - y := by ring
  have h3 : (0 - (z - x)) = x - z := by ring
  rwa [h1, h2, h3] at this

end Plane18.Order19
