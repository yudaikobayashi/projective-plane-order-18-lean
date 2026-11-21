import Plane18.OrbitMatrix

/-!
# Existence of orbit representatives
-/

open Finset Equiv
open scoped Classical

namespace Plane18

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [hp : Fact p.Prime]

/-- A non-fixed point is not fixed by any nonzero power `zact g m`. -/
lemma zact_free (hg : g ^ p = 1) {z : α} (hz : g z ≠ z) {m : ZMod p} (hm : zact g m z = z) :
    m = 0 := by
  by_contra hm0
  have hu : ∃ u : ZMod p, u * m = 1 := ⟨m⁻¹, inv_mul_cancel₀ hm0⟩
  obtain ⟨u, hu⟩ := hu
  have h : ((u.val * m.val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; simp [hu]
  have hdiv := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  have hone : 1 % p = 1 := Nat.one_mod_eq_one.mpr hp.out.ne_one
  have h1 : g ^ (u.val * m.val) = g := by
    rw [← pow_mod_eq_of_pow_eq_one hg (u.val * m.val), hdiv, hone, pow_one]
  have h2 : (g ^ m.val) z = z := hm
  have h3 : (g ^ (m.val * u.val)) z = z := by
    rw [pow_mul]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h2 u.val
  rw [mul_comm, h1] at h3
  exact hz h3

/-- The orbit relation on the non-fixed points. -/
def orbSetoid (hg : g ^ p = 1) : Setoid {z : α // g z ≠ z} where
  r z w := ∃ k : ZMod p, w.1 = zact g k z.1
  iseqv := by
    refine ⟨fun z => ⟨0, by simp [zact_zero]⟩, ?_, ?_⟩
    · rintro z w ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [hk, ← Equiv.Perm.mul_apply, ← zact_add g hg, neg_add_cancel, zact_zero]; rfl
    · rintro z w v ⟨k, hk⟩ ⟨l, hl⟩
      refine ⟨l + k, ?_⟩
      rw [hl, hk, zact_add g hg, Equiv.Perm.mul_apply]

/-- Orbit representatives exist. -/
theorem exists_reps (hg : g ^ p = 1) : ∃ r : ℕ, Nonempty (Reps g p r) := by
  letI := orbSetoid g p hg
  let Q := Quotient (orbSetoid g p hg)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine ⟨Fintype.card Q, ⟨⟨fun a => (Quotient.out (e.symm a)).1,
    fun a => (Quotient.out (e.symm a)).2, ?_⟩⟩⟩
  intro z hz
  have hq := Quotient.exact (Quotient.out_eq (⟦(⟨z, hz⟩ : {z : α // g z ≠ z})⟧ : Q))
  obtain ⟨k, hk⟩ := hq
  refine ⟨(e ⟦⟨z, hz⟩⟧, k), ?_, ?_⟩
  · simpa using hk
  · rintro ⟨b, l⟩ hbl
    have hbl' : z = zact g l (Quotient.out (e.symm b)).1 := hbl
    have hQ : (⟦Quotient.out (e.symm b)⟧ : Q) = ⟦⟨z, hz⟩⟧ := Quotient.sound ⟨l, hbl'⟩
    rw [Quotient.out_eq] at hQ
    have hb : b = e ⟦⟨z, hz⟩⟧ := by
      rw [← hQ]; simp
    subst hb
    have hk' : z = zact g k (Quotient.out (e.symm (e ⟦⟨z, hz⟩⟧))).1 := by simpa using hk
    have hl' := hbl'
    set w := (Quotient.out (e.symm (e ⟦⟨z, hz⟩⟧))).1 with hw
    have hwm : g w ≠ w := (Quotient.out (e.symm (e ⟦⟨z, hz⟩⟧))).2
    have hfix : zact g (-k + l) w = w := by
      rw [zact_add g hg, Equiv.Perm.mul_apply, ← hl', hk', ← Equiv.Perm.mul_apply,
        ← zact_add g hg, neg_add_cancel, zact_zero]
      rfl
    have := zact_free g p hg hwm hfix
    have hlk : l = k := by
      have : l = k := by
        have h0 : -k + l = 0 := this
        linear_combination h0
      exact this
    simp [hlk]

/-- The numbers of orbits, orbit points and fixed points add up. -/
theorem reps_card (hg : g ^ p = 1) {r : ℕ} (R : Reps g p r) :
    r * p + (univ.filter fun z => g z = z).card = Fintype.card α := by
  have h := sum_orbits R hg (K := ℚ) (fun z => if g z = z then (0 : ℚ) else 1) (by
    intro z hz; simp [hz])
  have hmov : ∀ (c : Fin r) (m : ZMod p), (if g (zact g m (R.x c)) = zact g m (R.x c) then (0 : ℚ) else 1) = 1 := by
    intro c m
    rw [if_neg (zact_moved hg (R.moved c) m)]
  simp only [hmov] at h
  have hsum : ∑ z : α, (if g z = z then (0 : ℚ) else 1)
      = ((univ.filter fun z => ¬ g z = z).card : ℚ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : g z = z <;> simp [hz]
  rw [hsum] at h
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have h2 : (univ.filter fun z => ¬ g z = z).card = r * p := by exact_mod_cast h
  rw [← h2, add_comm, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not _

end Plane18
