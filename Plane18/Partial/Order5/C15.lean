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

/-! ### Circulant blocks -/

section Blocks

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The matrix `B` with rows `(i, a)` (the orbit `tᵃ 𝒳ᵢ`) and columns `(j, b)` (the orbit
`tᵇ ℰⱼ`): `B_{(i,a),(j,b)} = c_{ij}(b - a)`. -/
def Bblk (c : I → J → ZMod 3 → ℕ) : I × ZMod 3 → J × ZMod 3 → ℕ :=
  fun x e => c x.1 e.1 (e.2 - x.2)

/-- `B̄_{ij} = Σ_b c_{ij}(b)`. -/
def Bbar (c : I → J → ZMod 3 → ℕ) : I → J → ℕ := fun i j => ∑ b, c i j b

lemma sum_zmod3 {R : Type*} [AddCommMonoid R] (g : ZMod 3 → R) : ∑ b, g b = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

/-- The shift `(j, b) ↦ (j, b + 1)` on the columns. -/
def shift (J : Type*) : Equiv.Perm (J × ZMod 3) :=
  Equiv.prodCongr (Equiv.refl J) (Equiv.addRight 1)

lemma shift_apply (e : J × ZMod 3) : shift J e = (e.1, e.2 + 1) := rfl

lemma onePerp_shift (x : J × ZMod 3 → ZMod 3) (hx : x ∈ onePerp (J × ZMod 3)) :
    Sym.tauP (shift J) x ∈ onePerp (J × ZMod 3) := by
  change ∑ e, x (shift J e) = 0
  rw [Equiv.sum_comp (shift J) x]
  exact hx

/-- `τ = Q_t` on `1^⊥ ⊆ 𝔽₃^{J × ℤ₃}`: `(τ z)(j, b) = z(j, b + 1)`. -/
noncomputable def tau : Module.End (ZMod 3) (onePerp (J × ZMod 3)) :=
  (Sym.tauP (shift J)).restrict onePerp_shift

lemma tau_apply (z : onePerp (J × ZMod 3)) (e : J × ZMod 3) :
    (tau z : J × ZMod 3 → ZMod 3) e = (z : J × ZMod 3 → ZMod 3) (e.1, e.2 + 1) := rfl

lemma tau_cube : (tau : Module.End (ZMod 3) (onePerp (J × ZMod 3))) ^ 3 = 1 := by
  refine LinearMap.ext fun z => Subtype.ext (funext fun e => ?_)
  simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, tau_apply]
  change (z : J × ZMod 3 → ZMod 3) (e.1, e.2 + 1 + 1 + 1) = (z : J × ZMod 3 → ZMod 3) e
  have : (e.1, e.2 + 1 + 1 + 1) = e := Prod.ext rfl (by
    change e.2 + 1 + 1 + 1 = e.2
    rw [add_assoc, add_assoc, show (1 + (1 + 1) : ZMod 3) = 0 from rfl, add_zero])
  rw [this]

/-- `BᵀB` is invariant under the shift of the columns. -/
lemma gram_shift (c : I → J → ZMod 3 → ℕ) (e e' : J × ZMod 3) :
    G (Bblk c) (shift J e) (shift J e') = G (Bblk c) e e' := by
  simp only [G, Matrix.of_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl I) (Equiv.addRight (1 : ZMod 3)))]
  refine Finset.sum_congr rfl fun ⟨i, a⟩ _ => ?_
  simp only [Bblk, shift_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    Equiv.coe_addRight, add_sub_add_right_eq_sub, id]

lemma form_eq_sum {X E : Type*} [Fintype X] [Fintype E] [DecidableEq E] (B : X → E → ℕ)
    (x y : onePerp E) :
    form B x y = ∑ e, ∑ e', (x : E → ZMod 3) e * G B e e' * (y : E → ZMod 3) e' := by
  rw [form_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- `τ` is an isometry of the form `BᵀB` on `1^⊥`. -/
lemma tau_iso (c : I → J → ZMod 3 → ℕ) (x y : onePerp (J × ZMod 3)) :
    form (Bblk c) (tau x) (tau y) = form (Bblk c) x y := by
  rw [form_eq_sum, form_eq_sum]
  set u : J × ZMod 3 → ZMod 3 := (x : J × ZMod 3 → ZMod 3)
  set v : J × ZMod 3 → ZMod 3 := (y : J × ZMod 3 → ZMod 3)
  change ∑ e, ∑ e', u (shift J e) * G (Bblk c) e e' * v (shift J e') = _
  calc ∑ e, ∑ e', u (shift J e) * G (Bblk c) e e' * v (shift J e')
      = ∑ e, ∑ e', u (shift J e) * G (Bblk c) (shift J e) (shift J e') * v (shift J e') :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by rw [gram_shift]
    _ = ∑ e, ∑ e', u (shift J e) * G (Bblk c) (shift J e) e' * v e' :=
        Finset.sum_congr rfl fun e _ =>
          Equiv.sum_comp (shift J) (fun e' => u (shift J e) * G (Bblk c) (shift J e) e' * v e')
    _ = ∑ e, ∑ e', u e * G (Bblk c) e e' * v e' :=
        Equiv.sum_comp (shift J) (fun e => ∑ e', u e * G (Bblk c) e e' * v e')

/-- `π`: the sums over the `t`-cycles, `1^⊥ ⊆ 𝔽₃^{J × ℤ₃} → 1^⊥ ⊆ 𝔽₃^J`. -/
noncomputable def piSum : onePerp (J × ZMod 3) →ₗ[ZMod 3] onePerp J where
  toFun x := ⟨fun j => ∑ b, (x : J × ZMod 3 → ZMod 3) (j, b), by
    change ∑ j, ∑ b, (x : J × ZMod 3 → ZMod 3) (j, b) = 0
    rw [← Fintype.sum_prod_type']
    exact x.property⟩
  map_add' x y := by
    ext j
    simp [Finset.sum_add_distrib]
  map_smul' a x := by
    ext j
    simp [Finset.mul_sum]

lemma piSum_apply (x : onePerp (J × ZMod 3)) (j : J) :
    (piSum x : J → ZMod 3) j = ∑ b, (x : J × ZMod 3 → ZMod 3) (j, b) := rfl

lemma piSum_surjective : Function.Surjective (piSum (J := J)) := by
  intro w
  refine ⟨⟨fun e => if e.2 = 0 then (w : J → ZMod 3) e.1 else 0, ?_⟩, ?_⟩
  · change ∑ e : J × ZMod 3, (if e.2 = 0 then (w : J → ZMod 3) e.1 else 0) = 0
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact w.property
  · ext j
    rw [piSum_apply]
    simp

/-- `ν² z = (1 + τ + τ²) z = λ(π z)`: constant on each cycle. -/
lemma s_apply (z : onePerp (J × ZMod 3)) (e : J × ZMod 3) :
    (((1 + tau + tau ^ 2 : Module.End (ZMod 3) (onePerp (J × ZMod 3))) z :
      onePerp (J × ZMod 3)) : J × ZMod 3 → ZMod 3) e = (piSum z : J → ZMod 3) e.1 := by
  rw [piSum_apply, ← Equiv.sum_comp (Equiv.addLeft e.2), sum_zmod3]
  simp only [LinearMap.add_apply, one_apply_eq_self, pow_two, mul_apply_eq_comp,
    Submodule.coe_add, Pi.add_apply, tau_apply, Equiv.coe_addLeft, add_zero]
  rw [add_assoc e.2 1 1]
  rfl

/-- `Σ_{b'} (BᵀB)_{(j,b),(j',b')} = (B̄ᵀB̄)_{jj'}` (over `ℕ`). -/
lemma sum_gram_nat (c : I → J → ZMod 3 → ℕ) (e : J × ZMod 3) (j' : J) :
    ∑ b', ∑ x, Bblk c x e * Bblk c x (j', b') = ∑ i, Bbar c i e.1 * Bbar c i j' := by
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Bblk]
  calc ∑ a, ∑ b', c i e.1 (e.2 - a) * c i j' (b' - a)
      = ∑ a, c i e.1 (e.2 - a) * Bbar c i j' := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, Bbar]
        congr 1
        exact Equiv.sum_comp (Equiv.subRight a) (c i j')
    _ = Bbar c i e.1 * Bbar c i j' := by
        rw [← Finset.sum_mul, Bbar]
        congr 1
        exact Equiv.sum_comp (Equiv.subLeft e.2) (c i e.1)

/-- Lemma `c15Em3`, the identity: `(x, ν² z)_{BᵀB} = π(x)ᵀ B̄ᵀB̄ π(z)`. -/
theorem form_s_eq (c : I → J → ZMod 3 → ℕ) :
    (form (Bblk c)).compl₂ (1 + tau + tau ^ 2) = (form (Bbar c)).compl₁₂ piSum piSum := by
  ext x z
  rw [LinearMap.compl₂_apply, LinearMap.compl₁₂_apply, form_eq_sum, form_eq_sum]
  simp only [s_apply]
  set u : J × ZMod 3 → ZMod 3 := (x : J × ZMod 3 → ZMod 3)
  set w : J → ZMod 3 := (piSum z : J → ZMod 3)
  have hG : ∀ e j', ∑ b', G (Bblk c) e (j', b') = G (Bbar c) e.1 j' := by
    intro e j'
    simp only [G, Matrix.of_apply]
    rw [← Nat.cast_sum, sum_gram_nat]
  calc ∑ e, ∑ e', u e * G (Bblk c) e e' * w e'.1
      = ∑ e, ∑ j', u e * G (Bbar c) e.1 j' * w j' := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [← hG, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ j, ∑ j', (piSum x : J → ZMod 3) j * G (Bbar c) j j' * w j' := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, piSum_apply]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]

/-- `m₃`: the rank of `(x, z) ↦ (Bx, ν²Bz)` on `1^⊥ ⊆ 𝔽₃^{J × ℤ₃}`, `ν = τ - 1`, `ν² = 1 + τ + τ²`.
By `formRank_s_eq` it is `dim ν²(1^⊥ / rad)`, the number of Jordan blocks of length `3` of `ν` on
`1^⊥ / rad ≅ N`. -/
noncomputable def m3 (c : I → J → ZMod 3 → ℕ) : ℕ :=
  formRank ((form (Bblk c)).compl₂ (1 + tau + tau ^ 2))

/-- `m₃ = dim ν²(1^⊥ / rad)`. -/
theorem m3_eq_finrank (c : I → J → ZMod 3 → ℕ) :
    m3 c = finrank (ZMod 3) (LinearMap.range
      (((LinearMap.ker (form (Bblk c))).mapQ _ tau
        (ker_le_comap (tau_iso c) tau_cube) - 1) ^ 2)) :=
  formRank_s_eq (tau_iso c) tau_cube

/-- Lemma `c15Em3`: `m₃ = rank_{𝔽₃}(B̄ᵀB̄|_{1^⊥})`. -/
theorem m3_eq (c : I → J → ZMod 3 → ℕ) : m3 c = formRank (form (Bbar c)) := by
  rw [m3, form_s_eq, formRank_compl₁₂_of_surjective _ _ piSum_surjective]

/-- `3 m₃ ≤ r`. -/
theorem three_mul_m3_le (c : I → J → ZMod 3 → ℕ) : 3 * m3 c ≤ formRank (form (Bblk c)) :=
  three_mul_formRank_s_le (tau_iso c) tau_cube

/-- Lemma `c15Em3`, "in particular": with (F2) and the diagonal value (so `r ≤ 13` by
Proposition `o5mod3`), `rank_{𝔽₃}(B̄ᵀB̄|_{1^⊥}) ≤ 4`. -/
theorem c15Em3 {L0 : Type*} [Fintype L0] (c : I → J → ZMod 3 → ℕ)
    (f : J × ZMod 3 → L0 → Fin 3) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, Bblk c x e * Bblk c x e' = 5)
    (hdiag : ∀ e, ∑ x, Bblk c x e * Bblk c x e = 10) :
    formRank (form (Bbar c)) ≤ 4 := by
  have h1 := three_mul_m3_le c
  have h2 := Mod3.formRank_le f (Bblk c) hL hF2 hdiag
  rw [m3_eq] at h1
  omega

/-- The blocks of `Bᵀ`: `cᵀ_{ji}(s) = c_{ij}(-s)`. -/
def cT (c : I → J → ZMod 3 → ℕ) : J → I → ZMod 3 → ℕ := fun j i s => c i j (-s)

lemma Bblk_cT (c : I → J → ZMod 3 → ℕ) : Bblk (cT c) = fun e x => Bblk c x e := by
  funext e x
  simp only [Bblk, cT, neg_sub]

lemma Bbar_cT (c : I → J → ZMod 3 → ℕ) : Bbar (cT c) = fun j i => Bbar c i j := by
  funext j i
  exact Equiv.sum_comp (Equiv.neg (ZMod 3)) (c i j)

/-- Lemma `c15Em3`, dual statement: with the dual (F2) for words `g` on the rows and the
diagonal value `(BBᵀ)_{xx} = 10`, `rank_{𝔽₃}(B̄B̄ᵀ|_{1^⊥}) ≤ 4`. -/
theorem c15Em3_dual {P0 : Type*} [Fintype P0] (c : I → J → ZMod 3 → ℕ)
    (g : I × ZMod 3 → P0 → Fin 3) (hP : Fintype.card P0 = 13)
    (hF2 : ∀ x x', x ≠ x' → agree g x x' + ∑ e, Bblk c x e * Bblk c x' e = 5)
    (hdiag : ∀ x, ∑ e, Bblk c x e * Bblk c x e = 10) :
    formRank (form (fun j i => Bbar c i j)) ≤ 4 := by
  have h := c15Em3 (cT c) g hP (by rw [Bblk_cT]; exact hF2) (by rw [Bblk_cT]; exact hdiag)
  rwa [Bbar_cT] at h

end Blocks

end C15

/-! ### For the data of `W28.lean` -/

namespace O5Data

open C15 Mod3

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq E] [DecidableEq X]
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Lemma `c15Em3` for `O5Data`: if the rows and columns of `B` are indexed by `I × ℤ₃` and
`J × ℤ₃` (the `t`-cycles) with `B_{(i,a),(j,b)} = c_{ij}(b - a)`, then
`rank_{𝔽₃}(B̄ᵀB̄|_{1^⊥}) ≤ 4` and `rank_{𝔽₃}(B̄B̄ᵀ|_{1^⊥}) ≤ 4`. -/
theorem c15Em3 (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) (eX : X ≃ I × ZMod 3)
    (eE : E ≃ J × ZMod 3) (c : I → J → ZMod 3 → ℕ)
    (hB : ∀ x e, D.B x e = Bblk c (eX x) (eE e)) :
    formRank (form (Bbar c)) ≤ 4 ∧ formRank (form (fun j i => Bbar c i j)) ≤ 4 := by
  have hB' : ∀ y e, Bblk c y e = D.B (eX.symm y) (eE.symm e) := by
    intro y e
    rw [hB, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  constructor
  · refine C15.c15Em3 c (fun e => D.f (eE.symm e)) hL (fun e e' h => ?_) (fun e => ?_)
    · have h' : eE.symm e ≠ eE.symm e' := fun h'' => h (eE.symm.injective h'')
      rw [← D.F2 _ _ h']
      congr 1
      simp only [hB']
      exact Equiv.sum_comp eX.symm (fun x => D.B x (eE.symm e) * D.B x (eE.symm e'))
    · rw [← D.diag (eE.symm e)]
      simp only [hB']
      exact Equiv.sum_comp eX.symm (fun x => D.B x (eE.symm e) * D.B x (eE.symm e))
  · refine C15.c15Em3_dual c (fun x => D.g (eX.symm x)) D.card_P0 (fun x x' h => ?_) (fun x => ?_)
    · have h' : eX.symm x ≠ eX.symm x' := fun h'' => h (eX.symm.injective h'')
      rw [← D.F2_dual _ _ h']
      congr 1
      simp only [hB']
      exact Equiv.sum_comp eE.symm (fun e => D.B (eX.symm x) e * D.B (eX.symm x') e)
    · rw [← D.diag_row (eX.symm x)]
      simp only [hB']
      exact Equiv.sum_comp eE.symm (fun e => D.B (eX.symm x) e * D.B (eX.symm x) e)

end O5Data

end Order5
end Plane18
