import Plane18.Partial.Order5.SymDual

/-!
# Order-5 collineations: the group `C₁₅` with an elation, Lemma `c15Em3`

Paper `plane18-collineation-groups/paper/main.tex`, paragraph "The group `C₁₅` with an elation",
Lemma `c15Em3`.
-/

open Finset Module

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5
namespace C15

open Mod3

/-! ### General linear algebra -/

section Pullback

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Pulling a bilinear form back along a surjective linear map does not change its rank. -/
theorem formRank_compl₁₂_of_surjective (γ : LinearMap.BilinForm K V') (π : V →ₗ[K] V')
    (hπ : Function.Surjective π) : formRank (γ.compl₁₂ π π) = formRank γ := by
  let g : V →ₗ[K] V' ⧸ LinearMap.ker γ := (LinearMap.ker γ).mkQ ∘ₗ π
  have hg : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp hπ
  have hk : LinearMap.ker (γ.compl₁₂ π π) = LinearMap.ker g := by
    ext x
    simp only [LinearMap.mem_ker, g, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      ext w
      obtain ⟨z, rfl⟩ := hπ w
      simpa using LinearMap.congr_fun h z
    · intro h
      ext z
      simp [h]
  unfold formRank
  rw [hk]
  exact (g.quotKerEquivOfSurjective hg).finrank_eq

end Pullback

section Unipotent

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

lemma end_three_eq_zero : (3 : Module.End (ZMod 3) V) = 0 := by
  ext v
  change ((3 : ℕ) : Module.End (ZMod 3) V) v = 0
  rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul (ZMod 3)]
  rw [show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_smul]

variable (β : LinearMap.BilinForm (ZMod 3) V) (τ : Module.End (ZMod 3) V)

/-- `s = 1 + τ + τ² = (τ - 1)²` in characteristic `3`. -/
lemma sub_one_sq (τ : Module.End (ZMod 3) V) : (τ - 1) ^ 2 = 1 + τ + τ ^ 2 := by
  have h3 := end_three_eq_zero (V := V)
  have : (τ - 1) ^ 2 = 1 + τ + τ ^ 2 - 3 * τ := by noncomm_ring
  rw [this, h3, zero_mul, sub_zero]

variable {β τ}

lemma tau_cube_apply (h3 : τ ^ 3 = 1) (x : V) : τ (τ (τ x)) = x := by
  have := LinearMap.congr_fun h3 x
  simpa [pow_succ, mul_apply_eq_comp] using this

/-- `s = 1 + τ + τ²` is self-adjoint for an isometry with `τ³ = 1`. -/
lemma adj_s (hiso : ∀ x y, β (τ x) (τ y) = β x y) (h3 : τ ^ 3 = 1) (x z : V) :
    β x ((1 + τ + τ ^ 2 : Module.End (ZMod 3) V) z) = β ((1 + τ + τ ^ 2 : Module.End (ZMod 3) V) x) z := by
  have e1 : β x (τ z) = β (τ (τ x)) z := by
    rw [← hiso (τ (τ x)) z, tau_cube_apply h3]
  have e2 : β x (τ (τ z)) = β (τ x) z := by
    rw [← hiso x (τ (τ z)), tau_cube_apply h3]
  simp only [LinearMap.add_apply, one_apply_eq_self, pow_two, mul_apply_eq_comp, map_add,
    LinearMap.add_apply, e1, e2]
  ring

lemma ker_le_comap (hiso : ∀ x y, β (τ x) (τ y) = β x y) (h3 : τ ^ 3 = 1) :
    LinearMap.ker β ≤ (LinearMap.ker β).comap τ := by
  intro r hr
  rw [Submodule.mem_comap, LinearMap.mem_ker] at *
  ext z
  rw [← tau_cube_apply h3 z, hiso, hr]
  rfl

lemma mapQ_pow_mk (hτ : LinearMap.ker β ≤ (LinearMap.ker β).comap τ) (n : ℕ) (x : V) :
    ((LinearMap.ker β).mapQ (LinearMap.ker β) τ hτ ^ n) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((τ ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Submodule.mapQ_apply, pow_succ',
      mul_apply_eq_comp]

/-- `m₃ ≤ r / 3`: for an isometry `τ` with `τ³ = 1` over `𝔽₃` (so `ν = τ - 1` has `ν³ = 0` and
`ν² = 1 + τ + τ²`), the form `(x, z) ↦ β(x, ν² z)` has rank `dim ν²(V / rad β)`, and
`3 · dim ν²(V / rad β) ≤ dim (V / rad β)`. -/
theorem formRank_s_eq [FiniteDimensional (ZMod 3) V] (hiso : ∀ x y, β (τ x) (τ y) = β x y)
    (h3 : τ ^ 3 = 1) :
    formRank (β.compl₂ (1 + τ + τ ^ 2)) =
      finrank (ZMod 3) (LinearMap.range
        (((LinearMap.ker β).mapQ (LinearMap.ker β) τ (ker_le_comap hiso h3) - 1) ^ 2)) := by
  set R := LinearMap.ker β
  set τq := R.mapQ R τ (ker_le_comap hiso h3)
  set s := 1 + τ + τ ^ 2
  have hcomm : ((τq - 1) ^ 2) ∘ₗ R.mkQ = R.mkQ ∘ₗ s := by
    rw [sub_one_sq]
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.add_apply,
      one_apply_eq_self, s]
    rw [mapQ_pow_mk (ker_le_comap hiso h3) 2, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]
    rfl
  have hk : LinearMap.ker (β.compl₂ s) = LinearMap.ker (((τq - 1) ^ 2) ∘ₗ R.mkQ) := by
    rw [hcomm]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, R]
    constructor
    · intro h
      ext z
      rw [← adj_s hiso h3]
      exact LinearMap.congr_fun h z
    · intro h
      ext z
      rw [LinearMap.compl₂_apply, adj_s hiso h3, h]
  unfold formRank
  rw [hk, (((τq - 1) ^ 2) ∘ₗ R.mkQ).quotKerEquivRange.finrank_eq,
    LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ R)]

/-- `3 m₃ ≤ r`, where `m₃` is the rank of `(x, z) ↦ β(x, (1 + τ + τ²) z)` and `r` the rank of `β`. -/
theorem three_mul_formRank_s_le [FiniteDimensional (ZMod 3) V]
    (hiso : ∀ x y, β (τ x) (τ y) = β x y) (h3 : τ ^ 3 = 1) :
    3 * formRank (β.compl₂ (1 + τ + τ ^ 2)) ≤ formRank β := by
  rw [formRank_s_eq hiso h3]
  set R := LinearMap.ker β
  set τq := R.mapQ R τ (ker_le_comap hiso h3)
  have hq3 : τq ^ 3 = 1 := by
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with
    | H x => rw [mapQ_pow_mk, h3]; rfl
  have hν3 : (τq - 1) ^ 3 = 0 := by
    rw [Sym.sub_one_pow_three end_three_eq_zero, hq3, sub_self]
  have hsum := Sym.finrank_eq_sum_d_of_pow (τq - 1) hν3
  have h2 := Sym.finrank_range_pow (τq - 1) 2
  rw [hν3, LinearMap.range_zero, finrank_bot] at h2
  have a1 := Sym.d_antitone (τq - 1) (show 1 ≤ 2 by norm_num)
  have a0 := Sym.d_antitone (τq - 1) (show 0 ≤ 2 by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  show 3 * _ ≤ finrank (ZMod 3) (V ⧸ R)
  have h2' : finrank (ZMod 3) (LinearMap.range ((τq - 1) ^ 2)) = Sym.d (τq - 1) 2 :=
    h2.trans (zero_add _)
  rw [h2']
  omega

end Unipotent

end C15
end Order5
end Plane18
