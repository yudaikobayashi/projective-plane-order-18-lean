import Plane18.OrbitMatrix

/-!
# The orbit matrix and `Ā ᵀ A = n I`
-/

open Finset Matrix Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
  {σ : Collineation pl} {p r : ℕ} [NeZero p] (O : OrbitData σ p r)
  {K : Type*} [Field K] (ζ : K)

/-- `K`-valued incidence. -/
noncomputable def Ik (pl : ProjectivePlane P L n) (K : Type*) [Field K] (z : P) (ℓ : L) : K :=
  if pl.inc z ℓ then 1 else 0

/-- The orbit matrix `A_ab = ∑_k ζ^k N[x_a, σ^k y_b]`. -/
noncomputable def orbMat (a b : Fin r) : K :=
  ∑ k : ZMod p, zpowK ζ k * Ik pl K (O.pts.x a) (zact σ.toL k (O.lns.x b))

lemma Nw_formula (b : Fin r) (z : P) :
    ∑ ℓ : L, Ik pl K z ℓ * evec O.lns ζ b ℓ
      = ∑ k : ZMod p, zpowK ζ k * Ik pl K z (zact σ.toL k (O.lns.x b)) := by
  unfold evec
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (zact σ.toL k (O.lns.x b))]
  · simp [mul_comm]
  · intro ℓ _ hℓ
    simp [hℓ]
  · simp

section
variable (hσP : σ.toP ^ p = 1) (hσL : σ.toL ^ p = 1) (hζ : ζ ^ p = 1)
include hσP hσL hζ

lemma Ik_zact (m : ZMod p) (x : P) (ℓ : L) :
    Ik pl K (zact σ.toP m x) (zact σ.toL m ℓ) = Ik pl K x ℓ := by
  unfold Ik
  rw [if_congr (inc_zact σ m x ℓ) rfl rfl]

lemma Nw_orbit (b c : Fin r) (m : ZMod p) :
    ∑ k : ZMod p, zpowK ζ k * Ik pl K (zact σ.toP m (O.pts.x c)) (zact σ.toL k (O.lns.x b))
      = zpowK ζ m * orbMat O ζ c b := by
  unfold orbMat
  rw [Finset.mul_sum]
  calc ∑ k : ZMod p, zpowK ζ k * Ik pl K (zact σ.toP m (O.pts.x c)) (zact σ.toL k (O.lns.x b))
      = ∑ k' : ZMod p, zpowK ζ (m + k') *
          Ik pl K (zact σ.toP m (O.pts.x c)) (zact σ.toL (m + k') (O.lns.x b)) :=
        (Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun k' => rfl)).symm
    _ = ∑ k' : ZMod p, zpowK ζ m * (zpowK ζ k' * Ik pl K (O.pts.x c) (zact σ.toL k' (O.lns.x b))) := by
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [zpowK_add hζ, zact_add σ.toL hσL, Equiv.Perm.mul_apply,
          Ik_zact ζ hσP hσL hζ m (O.pts.x c) (zact σ.toL k' (O.lns.x b)), mul_assoc]

lemma Ik_fixed {z : P} (hz : σ.toP z = z) (k : ZMod p) (ℓ : L) :
    Ik pl K z (zact σ.toL k ℓ) = Ik pl K z ℓ := by
  have := Ik_zact (K := K) ζ hσP hσL hζ k z ℓ
  rwa [zact_fixed hσP hz] at this

lemma Nw_eq (hζsum : ∑ k : ZMod p, zpowK ζ k = 0) (b : Fin r) (z : P) :
    ∑ ℓ : L, Ik pl K z ℓ * evec O.lns ζ b ℓ = ∑ a : Fin r, orbMat O ζ a b * evec O.pts ζ a z := by
  rw [Nw_formula]
  by_cases hz : σ.toP z = z
  · have hR : ∑ a : Fin r, orbMat O ζ a b * evec O.pts ζ a z = 0 :=
      Finset.sum_eq_zero (fun a _ => by rw [evec_fixed O.pts ζ hσP a hz, mul_zero])
    rw [hR]
    have : ∀ k : ZMod p, Ik pl K z (zact σ.toL k (O.lns.x b)) = Ik pl K z (O.lns.x b) :=
      fun k => Ik_fixed ζ hσP hσL hζ hz k _
    simp only [this]
    rw [← Finset.sum_mul, hζsum, zero_mul]
  · obtain ⟨⟨c, m⟩, hc, _⟩ := O.pts.cover z hz
    simp only at hc
    subst hc
    rw [Nw_orbit O ζ hσP hσL hζ b c m]
    simp only [evec_orbit O.pts ζ hσP]
    rw [Finset.sum_eq_single c]
    · simp [mul_comm]
    · intro a _ ha
      simp [ha]
    · simp

end

end Plane18
