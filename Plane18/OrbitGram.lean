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

lemma Ik_gram (ℓ ℓ' : L) :
    ∑ z : P, Ik pl K z ℓ * Ik pl K z ℓ' = (n : K) * (if ℓ = ℓ' then 1 else 0) + 1 := by
  have h := pl.card_points_on ℓ ℓ'
  have e : ∑ z : P, Ik pl K z ℓ * Ik pl K z ℓ'
      = ((univ.filter fun x => pl.inc x ℓ ∧ pl.inc x ℓ').card : K) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold Ik
    by_cases a : pl.inc z ℓ <;> by_cases b : pl.inc z ℓ' <;> simp [a, b]
  rw [e, h]
  by_cases hll : ℓ = ℓ' <;> simp [hll]

/-- `Nᵀ N = n I + J` in the Hermitian form: `⟨N w, N w'⟩ = n ⟨w, w'⟩ + (∑ ρ w)(∑ w')`. -/
lemma hermitian_N (ρ : K →+* K) (w w' : L → K) :
    ∑ z : P, ρ (∑ ℓ : L, Ik pl K z ℓ * w ℓ) * (∑ ℓ' : L, Ik pl K z ℓ' * w' ℓ')
      = (n : K) * ∑ ℓ : L, ρ (w ℓ) * w' ℓ + (∑ ℓ : L, ρ (w ℓ)) * (∑ ℓ' : L, w' ℓ') := by
  have hρI : ∀ z ℓ, ρ (Ik pl K z ℓ) = Ik pl K z ℓ := by
    intro z ℓ; unfold Ik; split_ifs <;> simp
  simp only [map_sum, map_mul, hρI, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ ℓ : L, ∑ z : P, ∑ ℓ' : L, Ik pl K z ℓ * ρ (w ℓ) * (Ik pl K z ℓ' * w' ℓ')
      = ∑ ℓ' : L, ρ (w ℓ) * w' ℓ' * ((n : K) * (if ℓ = ℓ' then 1 else 0) + 1) := by
    intro ℓ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    rw [← Ik_gram (ℓ := ℓ) (ℓ' := ℓ') (K := K) (pl := pl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp only [this]
  simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_eq_single ℓ]
    · simp; ring
    · intro ℓ' _ h; simp [Ne.symm h]
    · simp

/-- Expansion of the Hermitian form on combinations of orthogonal vectors. -/
lemma hermitian_u (ρ : K →+* K) (u : Fin r → P → K) (F G : Fin r → K)
    (hu : ∀ a a', ∑ z : P, ρ (u a z) * u a' z = if a = a' then (p : K) else 0) :
    ∑ z : P, ρ (∑ a : Fin r, F a * u a z) * (∑ a : Fin r, G a * u a z)
      = (∑ a : Fin r, ρ (F a) * G a) * p := by
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : Fin r, ∑ z : P, ∑ a' : Fin r, ρ (F a) * ρ (u a z) * (G a' * u a' z)
      = ∑ a' : Fin r, ρ (F a) * G a' * (if a = a' then (p : K) else 0) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← hu a a', Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp only [this]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ h; simp [Ne.symm h]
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

/-- **The orbit matrix satisfies `Ā ᵀ A = n I`.** -/
theorem orbMat_gram (hζsum : ∑ k : ZMod p, zpowK ζ k = 0) (ρ : K →+* K)
    (hρ : ∀ k : ZMod p, ρ (zpowK ζ k) = zpowK ζ (-k)) (hp : (p : K) ≠ 0) (b b' : Fin r) :
    ∑ a : Fin r, ρ (orbMat O ζ a b) * orbMat O ζ a b' = (n : K) * (if b = b' then 1 else 0) := by
  have hL := hermitian_N (pl := pl) ρ (evec O.lns ζ b) (evec O.lns ζ b')
  have hR := hermitian_u (p := p) ρ (fun a z => evec O.pts ζ a z)
    (fun a => orbMat O ζ a b) (fun a => orbMat O ζ a b')
    (fun a a' => inner_evec O.pts ζ hσP ρ hζ hρ a a')
  simp only [← Nw_eq O ζ hσP hσL hζ hζsum] at hR
  rw [hL, sum_evec O.lns ζ hσL hζsum b', inner_evec O.lns ζ hσL ρ hζ hρ b b', mul_zero,
    add_zero] at hR
  apply mul_right_cancel₀ hp
  rw [← hR]
  by_cases h : b = b' <;> simp [h]

end

end Plane18
