import Plane18.Collineation
import Plane18.NormParity

/-!
# Powers of a permutation indexed by `ZMod p`, and the orbit matrix (first part)
-/

open Finset Matrix Equiv
open scoped Classical

namespace Plane18

lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {g : M} {p : ℕ} (hg : g ^ p = 1) (m : ℕ) :
    g ^ (m % p) = g ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hg, one_pow, mul_one]

section zact

variable {α : Type*} (g : Equiv.Perm α) {p : ℕ} [NeZero p]

/-- `g ^ k` for `k : ZMod p`, when `g ^ p = 1`. -/
def zact (g : Equiv.Perm α) (k : ZMod p) : Equiv.Perm α := g ^ k.val

lemma zact_add (hg : g ^ p = 1) (j k : ZMod p) :
    zact g (j + k) = zact g j * zact g k := by
  simp only [zact, ZMod.val_add, ← pow_add]
  exact pow_mod_eq_of_pow_eq_one hg _

lemma zact_zero : zact g (0 : ZMod p) = 1 := by simp [zact]

end zact

section incidence

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
  (σ : Collineation pl)

/-- Powers of a collineation preserve incidence. -/
lemma inc_pow (m : ℕ) (z : P) (ℓ : L) :
    pl.inc ((σ.toP ^ m) z) ((σ.toL ^ m) ℓ) ↔ pl.inc z ℓ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [σ.inc_iff, ih]

lemma inc_zact {p : ℕ} [NeZero p] (k : ZMod p) (z : P) (ℓ : L) :
    pl.inc (zact σ.toP k z) (zact σ.toL k ℓ) ↔ pl.inc z ℓ :=
  inc_pow σ k.val z ℓ

end incidence

section roots

variable {K : Type*} [Field K] {p : ℕ} [NeZero p] {ζ : K}

/-- `ζ ^ k` for `k : ZMod p`. -/
def zpowK (ζ : K) (k : ZMod p) : K := ζ ^ k.val

lemma zpowK_add (hζ : ζ ^ p = 1) (j k : ZMod p) : zpowK ζ (j + k) = zpowK ζ j * zpowK ζ k := by
  simp only [zpowK, ZMod.val_add, ← pow_add]
  exact pow_mod_eq_of_pow_eq_one hζ _

end roots

section reps

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [NeZero p] (r : ℕ)

/-- Representatives `x_a` (`a < r`) of the non-fixed orbits of `g` (with `g ^ p = 1`): every
non-fixed point is uniquely `g^k x_a`. -/
structure Reps where
  x : Fin r → α
  moved : ∀ a, g (x a) ≠ x a
  cover : ∀ z : α, g z ≠ z → ∃! ak : Fin r × ZMod p, z = zact g ak.2 (x ak.1)

variable {g p r} (R : Reps g p r) {K : Type*} [Field K] (ζ : K)

/-- The eigenvector attached to the orbit `a`: `z = g^k x_a ↦ ζ^k`, and `0` elsewhere. -/
noncomputable def evec (a : Fin r) (z : α) : K :=
  ∑ k : ZMod p, if z = zact g k (R.x a) then zpowK ζ k else 0

variable (hg : g ^ p = 1)
include hg

lemma zact_fixed {z : α} (hz : g z = z) (k : ZMod p) : zact g k z = z := by
  simp only [zact]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hz _

lemma zact_moved {x : α} (hx : g x ≠ x) (m : ZMod p) : g (zact g m x) ≠ zact g m x := by
  intro h
  apply hx
  have h2 : g (zact g m x) = zact g m (g x) := by
    simp only [zact]
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  rw [h2] at h
  exact (zact g m).injective h

lemma cover_eq {a a' : Fin r} {m k : ZMod p}
    (h : zact g m (R.x a') = zact g k (R.x a)) : a' = a ∧ m = k := by
  have hmoved := zact_moved hg (R.moved a') m
  obtain ⟨⟨c, j⟩, hc, huniq⟩ := R.cover _ hmoved
  have h1 := huniq (a', m) rfl
  have h2 := huniq (a, k) h
  have := h1.trans h2.symm
  simpa [Prod.ext_iff] using this

lemma evec_fixed (a : Fin r) {z : α} (hz : g z = z) : evec R ζ a z = 0 := by
  unfold evec
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ite_eq_right_iff]
  intro h
  exfalso
  have h1 : R.x a = zact g (-k) z := by
    rw [h, ← Equiv.Perm.mul_apply, ← zact_add g hg, neg_add_cancel, zact_zero]; rfl
  rw [zact_fixed hg hz] at h1
  apply R.moved a
  rw [h1]; exact hz

lemma evec_orbit (a a' : Fin r) (m : ZMod p) :
    evec R ζ a (zact g m (R.x a')) = if a = a' then zpowK ζ m else 0 := by
  unfold evec
  by_cases h : a = a'
  · subst h
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      rw [ite_eq_right_iff]
      intro hmk
      exact absurd (cover_eq R hg hmk).2.symm hk
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right_iff]
    intro hmk
    exact absurd (cover_eq R hg hmk).1.symm h

/-- Summing a function vanishing on fixed points over the orbits. -/
lemma sum_orbits (F : α → K) (hF : ∀ z, g z = z → F z = 0) :
    ∑ z : α, F z = ∑ c : Fin r, ∑ m : ZMod p, F (zact g m (R.x c)) := by
  classical
  have hinj : Set.InjOn (fun cm : Fin r × ZMod p => zact g cm.2 (R.x cm.1)) (Finset.univ : Finset (Fin r × ZMod p)) := by
    intro cm _ cm' _ h
    have := cover_eq R hg (a := cm'.1) (a' := cm.1) (m := cm.2) (k := cm'.2) h
    exact Prod.ext this.1 this.2
  have himg : (Finset.univ : Finset (Fin r × ZMod p)).image
      (fun cm => zact g cm.2 (R.x cm.1)) = Finset.univ.filter fun z => g z ≠ z := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨c, m⟩, rfl⟩
      exact zact_moved hg (R.moved c) m
    · intro hz
      obtain ⟨⟨c, m⟩, hc, _⟩ := R.cover z hz
      exact ⟨(c, m), hc.symm⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z => g z ≠ z))]
  · rw [← himg, Finset.sum_image hinj, Fintype.sum_prod_type]
  · intro z _ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
    exact hF z hz

variable (ρ : K →+* K)

/-- `⟨u_a, u_a'⟩ = p δ_{aa'}` for the Hermitian form `∑ ρ(u) v`. -/
lemma inner_evec (hζ : ζ ^ p = 1) (hρ : ∀ k : ZMod p, ρ (zpowK ζ k) = zpowK ζ (-k))
    (a a' : Fin r) :
    ∑ z : α, ρ (evec R ζ a z) * evec R ζ a' z = if a = a' then (p : K) else 0 := by
  rw [sum_orbits R hg (fun z => ρ (evec R ζ a z) * evec R ζ a' z) (by
    intro z hz; rw [evec_fixed R ζ hg a' hz, mul_zero])]
  simp only [evec_orbit R ζ hg]
  rw [Finset.sum_eq_single a']
  · by_cases h : a = a'
    · subst h
      simp only [if_true]
      have : ∀ m : ZMod p, ρ (zpowK ζ m) * zpowK ζ m = 1 := by
        intro m
        rw [hρ, ← zpowK_add hζ, neg_add_cancel]
        simp [zpowK]
      simp [this]
    · simp [h]
  · intro c _ hc
    simp [hc, Ne.symm hc]
  · simp

/-- `∑_z u_a(z) = 0` when `∑_k ζ^k = 0`. -/
lemma sum_evec (hζsum : ∑ k : ZMod p, zpowK ζ k = 0) (a : Fin r) :
    ∑ z : α, evec R ζ a z = 0 := by
  rw [sum_orbits R hg (fun z => evec R ζ a z) (fun z hz => evec_fixed R ζ hg a hz)]
  simp only [evec_orbit R ζ hg]
  rw [Finset.sum_eq_single a]
  · simpa using hζsum
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

end reps

/-- Orbit representatives for points and lines. -/
structure OrbitData {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
    (σ : Collineation pl) (p : ℕ) [NeZero p] (r : ℕ) where
  pts : Reps σ.toP p r
  lns : Reps σ.toL p r

end Plane18
