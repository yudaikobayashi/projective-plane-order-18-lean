import Plane18.NormParityGeom
import Plane18.Reps
import Plane18.Order17

/-!
# No collineation of order 17 with 20 fixed points in a plane of order 18
-/

open Finset Equiv NumberField IsCyclotomicExtension.Rat
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

/-- Orbit data with equal numbers of point and line orbits exists. -/
theorem exists_orbitData (σ : Collineation pl) (p : ℕ) [Fact p.Prime] (hn : 0 < n)
    (hσP : σ.toP ^ p = 1) (hσL : σ.toL ^ p = 1) :
    ∃ r : ℕ, r * p + σ.fixedPts.card = n ^ 2 + n + 1 ∧ Nonempty (OrbitData σ p r) := by
  obtain ⟨r, ⟨R⟩⟩ := exists_reps σ.toP p hσP
  obtain ⟨r', ⟨R'⟩⟩ := exists_reps σ.toL p hσL
  have h1 := reps_card σ.toP p hσP R
  have h2 := reps_card σ.toL p hσL R'
  have hf : σ.fixedPts.card = σ.fixedLines.card := σ.card_fixedPts_eq_card_fixedLines hn
  have e1 : (univ.filter fun z => σ.toP z = z).card = σ.fixedPts.card := rfl
  have e2 : (univ.filter fun z => σ.toL z = z).card = σ.fixedLines.card := rfl
  rw [e1, pl.card_points] at h1
  rw [e2, pl.card_lines] at h2
  have hrr : r = r' := by
    have : r * p = r' * p := by omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne p)) this
  subst hrr
  exact ⟨r, h1, ⟨⟨R, R'⟩⟩⟩

/-- The norm-parity lemma for a collineation of prime order. -/
theorem collineation_norm_parity (σ : Collineation pl) (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : ℕ) [Fact q.Prime] (hcop : q.Coprime p)
    (hneg : (-1 : (ZMod p)ˣ) ∈ Subgroup.zpowers (ZMod.unitOfCoprime q hcop))
    (hn : 0 < n) (hσP : σ.toP ^ p = 1) (hσL : σ.toL ^ p = 1) :
    ∃ r : ℕ, r * p + σ.fixedPts.card = n ^ 2 + n + 1 ∧ Even (r * padicValNat q n) := by
  obtain ⟨r, hr, ⟨O⟩⟩ := exists_orbitData σ p hn hσP hσL
  refine ⟨r, hr, ?_⟩
  exact norm_parity p K q hcop hneg ((galEquivZMod p K).symm (-1)) (by simp) σ hσP hσL r O hn.ne'

/-- **Homology case excluded.** -/
theorem no_f20 (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσP : σ.toP ^ 17 = 1) (hσL : σ.toL ^ 17 = 1) : σ.fixedPts.card ≠ 20 := by
  intro hf
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, hr, heven⟩ := collineation_norm_parity σ 17 (CyclotomicField 17 ℚ) 2
    (by norm_num) neg_one_mem_zpowers_two (by norm_num) hσP hσL
  rw [hf] at hr
  have hr19 : r = 19 := by omega
  have hv : padicValNat 2 18 = 1 := by
    have : (18 : ℕ) = 2 ^ 1 * 9 := by norm_num
    rw [this, Nat.padicValNat_def, multiplicity_base_pow_mul (by norm_num) (by norm_num),
      multiplicity_eq_zero_of_not_dvd (by norm_num)]
  rw [hr19, hv] at heven
  exact absurd heven (by decide)

end Plane18
