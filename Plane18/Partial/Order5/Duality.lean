import Mathlib

/-!
# Order-5 collineations: the `J = ∅` / `U = ∅` duality (linear-algebra core)

Working notes `code18/theory/shapes_hand3/NOTES.md`, Theorem 1 (re-checked in `theory/verify6`).
The reduced invariant code `C'` (length `80`, self-dual) has its coordinates split as
`K = fixed points ∪ free orbits` and `Kᶜ = ∞ ∪ orbits on lines of π₀`, both of size `40`.
The words with `J = ∅` are exactly `C'_K` (the words supported in `K`), and `C'_{Kᶜ}` maps onto
the words with `U = ∅` with a kernel of dimension `1`.

Here we prove the abstract statements, over an arbitrary field `F` (in the application
`F = ZMod 2`) and the standard dot product on `ι → F`:

* `Duality.finrank_inf_supp_eq` : if `C` is self-dual and `|K| = |Kᶜ|`, then
  `dim (C ⊓ supp K) = dim (C ⊓ supp Kᶜ)`.
* `Duality.finrank_W_eq` : with `W ≃ C ⊓ supp K` and a surjection `C ⊓ supp Kᶜ → R` whose kernel
  has dimension `1`, `dim W = 1 + dim R`.
* `Duality.card_W_eq` : the same over `ZMod 2` as `|W| = 2 |R|`.

Not formalised here: the identification of `W`, `R_U` and the map with the plane (the hypotheses
of `finrank_W_eq`).
-/

namespace Duality

open Module

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vectors supported in `K`. -/
def supp (K : Finset ι) : Submodule F (ι → F) where
  carrier := {x | ∀ i, i ∉ K → x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_supp {K : Finset ι} {x : ι → F} : x ∈ supp (F := F) K ↔ ∀ i, i ∉ K → x i = 0 :=
  Iff.rfl

/-- `supp K ≃ (K → F)`. -/
def suppEquiv (K : Finset ι) : supp (F := F) K ≃ₗ[F] (K → F) where
  toFun x i := x.1 i
  invFun y := ⟨fun i => if h : i ∈ K then y ⟨i, h⟩ else 0, by
    intro i hi
    simp [hi]⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    ext i
    by_cases h : i ∈ K
    · simp [h]
    · simp [h, x.2 i h]
  right_inv y := by
    ext ⟨i, h⟩
    simp [h]

omit [Fintype ι] in
theorem finrank_supp (K : Finset ι) : finrank F (supp (F := F) K) = K.card := by
  rw [(suppEquiv K).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The dot product as a bilinear form. -/
def dot : LinearMap.BilinForm F (ι → F) := Matrix.toBilin' 1

theorem dot_apply (x y : ι → F) : (dot : LinearMap.BilinForm F (ι → F)) x y = x ⬝ᵥ y := by
  simp [dot, Matrix.toBilin'_apply']

theorem dot_nondegenerate : (dot : LinearMap.BilinForm F (ι → F)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · ext i
    have := hx (Pi.single i 1)
    simpa [dot_apply] using this
  · ext i
    have := hy (Pi.single i 1)
    simpa [dot_apply] using this

theorem mem_orth {W : Submodule F (ι → F)} {x : ι → F} :
    x ∈ (dot : LinearMap.BilinForm F (ι → F)).orthogonal W ↔ ∀ w ∈ W, w ⬝ᵥ x = 0 := by
  simp [dot_apply]

theorem finrank_orth (W : Submodule F (ι → F)) :
    finrank F ((dot : LinearMap.BilinForm F (ι → F)).orthogonal W) = Fintype.card ι - finrank F W := by
  rw [LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate, finrank_fintype_fun_eq_card]

theorem orth_supp (K : Finset ι) :
    (dot : LinearMap.BilinForm F (ι → F)).orthogonal (supp K) = supp Kᶜ := by
  ext x
  rw [mem_orth, mem_supp]
  constructor
  · intro h i hi
    have hi' : i ∈ K := by simpa using hi
    have hs : (Pi.single i 1 : ι → F) ∈ supp K := by
      intro j hj
      have : j ≠ i := fun e => hj (e ▸ hi')
      simp [this]
    simpa using h _ hs
  · intro h w hw
    rw [dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ K
    · rw [h i (by simpa using hi), mul_zero]
    · rw [hw i hi, zero_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem orth_sup (B : LinearMap.BilinForm F (ι → F)) (V W : Submodule F (ι → F)) :
    B.orthogonal (V ⊔ W) = B.orthogonal V ⊓ B.orthogonal W := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun v hv => h v (Submodule.mem_sup_left hv),
      fun w hw => h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨hV, hW⟩ u hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add, LinearMap.add_apply, hV v hv, hW w hw, add_zero]

/-- **Theorem 1 (linear-algebra core).** For a self-dual code `C` (w.r.t. the dot product) and a
split of the coordinates `K ⊔ Kᶜ` into two halves of equal size, the subcodes supported in `K` and
in `Kᶜ` have the same dimension. -/
theorem finrank_inf_supp_eq (C : Submodule F (ι → F))
    (hC : ∀ x : ι → F, x ∈ C ↔ ∀ c ∈ C, c ⬝ᵥ x = 0)
    (K : Finset ι) (hK : K.card = Kᶜ.card) :
    finrank F (C ⊓ supp K : Submodule F (ι → F)) = finrank F (C ⊓ supp Kᶜ : Submodule F (ι → F)) := by
  set B : LinearMap.BilinForm F (ι → F) := dot
  have hCo : B.orthogonal C = C := by
    ext x; rw [mem_orth, hC]
  -- `dim C = n / 2`
  have h1 : finrank F C = Fintype.card ι - finrank F C := by
    conv_lhs => rw [← hCo]
    exact finrank_orth C
  have hCle : finrank F C ≤ Fintype.card ι := by
    have := Submodule.finrank_le C
    rwa [finrank_fintype_fun_eq_card] at this
  -- `(C ⊔ supp K)^⊥ = C ⊓ supp Kᶜ`
  have h2 : B.orthogonal (C ⊔ supp K) = C ⊓ supp Kᶜ := by
    rw [orth_sup, hCo, orth_supp]
  have h3 : finrank F (C ⊓ supp Kᶜ : Submodule F (ι → F)) =
      Fintype.card ι - finrank F (C ⊔ supp K : Submodule F (ι → F)) := by
    rw [← h2]; exact finrank_orth _
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq C (supp (F := F) K)
  rw [finrank_supp] at h4
  have hsle : finrank F (C ⊔ supp K : Submodule F (ι → F)) ≤ Fintype.card ι := by
    have := Submodule.finrank_le (C ⊔ supp (F := F) K)
    rwa [finrank_fintype_fun_eq_card] at this
  have hn : K.card + Kᶜ.card = Fintype.card ι := by
    rw [Finset.card_compl]; have := K.card_le_univ; omega
  omega

/-- **Corollary.** `dim W = 1 + dim R_U`, given `W ≃ C'_K` and a surjection `C'_{Kᶜ} → R_U`
with one-dimensional kernel. -/
theorem finrank_W_eq (C : Submodule F (ι → F))
    (hC : ∀ x : ι → F, x ∈ C ↔ ∀ c ∈ C, c ⬝ᵥ x = 0)
    (K : Finset ι) (hK : K.card = Kᶜ.card)
    {W R : Type*} [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R]
    (e : W ≃ₗ[F] (C ⊓ supp K : Submodule F (ι → F)))
    (f : (C ⊓ supp Kᶜ : Submodule F (ι → F)) →ₗ[F] R) (hf : Function.Surjective f)
    (hker : finrank F (LinearMap.ker f) = 1) :
    finrank F W = 1 + finrank F R := by
  rw [e.finrank_eq, finrank_inf_supp_eq C hC K hK,
    ← LinearMap.finrank_range_add_finrank_ker f, LinearMap.range_eq_top.mpr hf, finrank_top,
    hker, add_comm]

/-- The corollary over `ZMod 2` in the form of the notes: `|W| = 2 |R_U|`. -/
theorem card_W_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule (ZMod 2) (ι → ZMod 2))
    (hC : ∀ x : ι → ZMod 2, x ∈ C ↔ ∀ c ∈ C, c ⬝ᵥ x = 0)
    (K : Finset ι) (hK : K.card = Kᶜ.card)
    {W R : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup R] [Module (ZMod 2) R]
    [Fintype W] [Fintype R]
    (e : W ≃ₗ[ZMod 2] (C ⊓ supp K : Submodule (ZMod 2) (ι → ZMod 2)))
    (f : (C ⊓ supp Kᶜ : Submodule (ZMod 2) (ι → ZMod 2)) →ₗ[ZMod 2] R)
    (hf : Function.Surjective f) (hker : finrank (ZMod 2) (LinearMap.ker f) = 1) :
    Fintype.card W = 2 * Fintype.card R := by
  have hfin : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  have hfinR : FiniteDimensional (ZMod 2) R := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := R), finrank_W_eq C hC K hK e f hf hker,
    ZMod.card, pow_add, pow_one]

end Duality
