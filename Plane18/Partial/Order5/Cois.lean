import Plane18.Partial.Order5.Mod3
import Plane18.Partial.Order5.Duality

/-!
# Order-5 collineations: `W = B(1^⊥)` is not coisotropic when `r = 13`

Paper `plane18-collineation-groups/paper/main.tex`, Lemma `o5cois` (coisotropic case) and
Corollary `o5W19` (working notes `code18/theory/bdiscV/NOTES.md`).

`V = 𝔽₃^X` with the standard dot product (`Duality.dot`), `W = B(1^⊥) ⊆ V`, `W^⊥` its orthogonal.

* `Cois.finrank_eq_of_basis_mod` : if `z` (`r` vectors of `W`) is a basis of `W` modulo `Y ≤ W`,
  then `dim W = r + dim Y`.
* `Cois.hyperbolic` (Lemma `o5cois`, coisotropic case, discriminant form): if `W^⊥ ⊆ W`,
  `k = dim W^⊥` and `z` is a basis of `W` modulo `W^⊥`, then `|X| = r + 2k` and
  `(-1)^k · det (zᵢ · zⱼ)` is a square. (Proof: a basis `y` of `W^⊥`, vectors `w` with
  `yᵢ · wⱼ = δᵢⱼ`, `z · w = 0`, `wᵢ · wⱼ = 0`; the family `z, y + 2w, y - 2w` is a basis of `V`
  with Gram matrix `diag(Gram z, I_k, -I_k)`, and the Gram determinant of a basis of `V` is a
  square.)
* `Cois.form_eq_dot`, `Cois.transfer` : `xᵀ G y = (Bx)·(By)`; a basis of `1^⊥` modulo the
  radical of `G|_{1^⊥}` maps to a basis of `W` modulo `W ∩ W^⊥`, with the same Gram matrix.
* `Cois.not_coisotropic`, `Cois.finrank_W_le` (Corollary `o5W19`): if `|L0| = 13`, `|X| = 27`
  and `r = 13`, then `W^⊥ ⊄ W` and `dim W ≤ 19`.
* `O5Data.not_coisotropic`, `O5Data.finrank_W_le` : the same for the data of `W28.lean`.

Not formalised: the general identity `disc N = (-1)^k disc P` of Lemma `o5cois` (only the
coisotropic case `P = 0` is proved, which is what Corollary `o5W19` uses), and Theorem `o5sym`
(Jordan blocks of unipotent isometries).
-/

open Finset Module Matrix

namespace Plane18
namespace Order5
namespace Cois

open Mod3

/-! ### General: dimension from a basis modulo a subspace -/

theorem finrank_eq_of_basis_mod {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W Y : Submodule K V) {r : ℕ} (z : Fin r → V)
    (hspan : Submodule.span K (Set.range z) ⊔ Y = W)
    (hind : ∀ c : Fin r → K, (∑ i, c i • z i) ∈ Y → c = 0) :
    finrank K W = r + finrank K Y := by
  have hli : LinearIndependent K z :=
    Fintype.linearIndependent_iff.mpr fun c hc => by
      have := hind c (hc ▸ Y.zero_mem)
      simp [this]
  have hinf : Submodule.span K (Set.range z) ⊓ Y = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv1
    have := hind c hv2
    simp [this]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (Set.range z)) Y
  rw [hspan, hinf, finrank_bot, finrank_span_eq_card hli, Fintype.card_fin] at h
  omega

/-! ### The standard form on `𝔽₃^X` -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The standard dot product on `𝔽₃^X`. -/
noncomputable abbrev dot3 : LinearMap.BilinForm (ZMod 3) (X → ZMod 3) := Duality.dot

lemma dot3_apply (x y : X → ZMod 3) : (dot3 : LinearMap.BilinForm (ZMod 3) (X → ZMod 3)) x y =
    x ⬝ᵥ y :=
  Duality.dot_apply x y

lemma ker_dot3 : LinearMap.ker (dot3 : LinearMap.BilinForm (ZMod 3) (X → ZMod 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  rw [Submodule.mem_bot]
  ext i
  have := LinearMap.congr_fun hv (Pi.single i 1)
  simpa [dot3_apply] using this

lemma finrank_add_finrank_orth (W : Submodule (ZMod 3) (X → ZMod 3)) :
    finrank (ZMod 3) W + finrank (ZMod 3) (dot3.orthogonal W) = Fintype.card X := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := dot3) W
  have hk : W ⊓ LinearMap.ker (dot3 : LinearMap.BilinForm (ZMod 3) (X → ZMod 3)) = ⊥ := by
    rw [ker_dot3, inf_bot_eq]
  rw [hk, finrank_bot, add_zero, finrank_fintype_fun_eq_card] at h
  exact h

lemma orth_dot {W : Submodule (ZMod 3) (X → ZMod 3)} {a b : X → ZMod 3} (ha : a ∈ W)
    (hb : b ∈ dot3.orthogonal W) : a ⬝ᵥ b = 0 := by
  rw [← dot3_apply]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hb) a ha

/-! ### The hyperbolic lemma (coisotropic case of Lemma `o5cois`) -/

/-- Lemma `o5cois`, coisotropic case: if `W^⊥ ⊆ W`, `k = dim W^⊥`, and `z` is a basis of `W`
modulo `W^⊥`, then `|X| = r + 2k` and `(-1)^k det(zᵢ · zⱼ)` is a square. -/
theorem hyperbolic (W : Submodule (ZMod 3) (X → ZMod 3)) (hco : dot3.orthogonal W ≤ W) {r : ℕ}
    (z : Fin r → X → ZMod 3) (hzW : ∀ i, z i ∈ W)
    (hspan : Submodule.span (ZMod 3) (Set.range z) ⊔ dot3.orthogonal W = W)
    (hind : ∀ c : Fin r → ZMod 3, (∑ i, c i • z i) ∈ dot3.orthogonal W → c = 0) :
    Fintype.card X = r + 2 * finrank (ZMod 3) (dot3.orthogonal W) ∧
      IsSquare ((-1) ^ finrank (ZMod 3) (dot3.orthogonal W) * (Mod3.gram dot3 z).det) := by
  set Wp := dot3.orthogonal W with hWp
  set k := finrank (ZMod 3) Wp with hk
  have hW : finrank (ZMod 3) W = r + k := finrank_eq_of_basis_mod W Wp z hspan hind
  have hcard : Fintype.card X = r + 2 * k := by
    have := finrank_add_finrank_orth W
    rw [hW] at this
    rw [← this]
    ring
  refine ⟨hcard, ?_⟩
  -- a basis `y` of `W^⊥`
  let bY := Module.finBasis (ZMod 3) Wp
  let y : Fin k → X → ZMod 3 := fun i => (bY i : X → ZMod 3)
  have hyWp : ∀ i, y i ∈ Wp := fun i => (bY i).property
  have hyW : ∀ i, y i ∈ W := fun i => hco (hyWp i)
  have hyy : ∀ i j, y i ⬝ᵥ y j = 0 := fun i j => orth_dot (hyW i) (hyWp j)
  have hzy : ∀ l j, z l ⬝ᵥ y j = 0 := fun l j => orth_dot (hzW l) (hyWp j)
  have hyz : ∀ j l, y j ⬝ᵥ z l = 0 := fun j l => by rw [dotProduct_comm]; exact hzy l j
  -- the map `T v = (y · v, z · v)` is onto
  let v0 : Fin k ⊕ Fin r → X → ZMod 3 := Sum.elim y z
  let T : (X → ZMod 3) →ₗ[ZMod 3] (Fin k ⊕ Fin r → ZMod 3) :=
    Matrix.mulVecLin (Matrix.of fun s x => v0 s x)
  have hT : ∀ v s, T v s = v0 s ⬝ᵥ v := fun v s => rfl
  have hkerT : LinearMap.ker T ≤ Wp := by
    intro v hv
    have hv0 : ∀ s, v0 s ⬝ᵥ v = 0 := fun s => by
      rw [← hT]; exact congrFun (LinearMap.mem_ker.mp hv) s
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    rw [dot3_apply]
    rw [← hspan] at hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
    have hav : a ⬝ᵥ v = 0 := by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp ha
      rw [sum_dotProduct]
      refine Finset.sum_eq_zero fun l _ => ?_
      have := hv0 (Sum.inr l)
      simp only [v0, Sum.elim_inr] at this
      rw [smul_dotProduct, this, smul_zero]
    have hbv : b ⬝ᵥ v = 0 := by
      have hb' := congrArg Subtype.val (bY.sum_repr ⟨b, hb⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hb'
      rw [← hb', sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_dotProduct]
      have := hv0 (Sum.inl j)
      simp only [v0, Sum.elim_inl, y] at this
      rw [this, smul_zero]
    rw [add_dotProduct, hav, hbv, add_zero]
  have hTsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := Submodule.finrank_mono hkerT
    have h3 : finrank (ZMod 3) (LinearMap.range T) ≤ k + r := by
      have := Submodule.finrank_le (LinearMap.range T)
      rwa [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin] at this
    rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [finrank_fintype_fun_eq_card] at h1
    omega
  choose w' hw' using fun i : Fin k => hTsurj (Pi.single (Sum.inl i) 1)
  have hyw' : ∀ j i, y j ⬝ᵥ w' i = if j = i then 1 else 0 := by
    intro j i
    have := congrFun (hw' i) (Sum.inl j)
    rw [hT] at this
    simpa [v0, Pi.single_apply] using this
  have hzw' : ∀ l i, z l ⬝ᵥ w' i = 0 := by
    intro l i
    have := congrFun (hw' i) (Sum.inr l)
    rw [hT] at this
    simpa [v0, Pi.single_apply] using this
  -- make the `w` isotropic and mutually orthogonal
  let w : Fin k → X → ZMod 3 := fun i => w' i + ∑ j, (w' i ⬝ᵥ w' j) • y j
  have hyw : ∀ j i, y j ⬝ᵥ w i = if j = i then 1 else 0 := by
    intro j i
    simp [w, dotProduct_add, dotProduct_sum, dotProduct_smul, hyy, hyw']
  have hwy : ∀ i j, w i ⬝ᵥ y j = if j = i then 1 else 0 := by
    intro i j; rw [dotProduct_comm]; exact hyw j i
  have hzw : ∀ l i, z l ⬝ᵥ w i = 0 := by
    intro l i
    simp [w, dotProduct_add, dotProduct_sum, dotProduct_smul, hzy, hzw']
  have hwz : ∀ i l, w i ⬝ᵥ z l = 0 := by
    intro i l; rw [dotProduct_comm]; exact hzw l i
  have hww : ∀ i j, w i ⬝ᵥ w j = 0 := by
    intro i j
    have hw'y : ∀ a b, w' a ⬝ᵥ y b = if b = a then 1 else 0 := by
      intro a b; rw [dotProduct_comm]; exact hyw' b a
    simp only [w, dotProduct_add, add_dotProduct, dotProduct_sum, sum_dotProduct,
      dotProduct_smul, smul_dotProduct, hyy, hw'y, hyw', smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [dotProduct_comm (w' j) (w' i)]
    have h3 : (3 : ZMod 3) = 0 := rfl
    linear_combination (w' i ⬝ᵥ w' j) * h3
  -- the basis `z, y + 2w, y - 2w`
  let u : Fin r ⊕ (Fin k ⊕ Fin k) → X → ZMod 3 :=
    Sum.elim z (Sum.elim (fun i => y i + (2 : ZMod 3) • w i) (fun i => y i - (2 : ZMod 3) • w i))
  have hG : Mod3.gram dot3 u =
      Matrix.fromBlocks (Mod3.gram dot3 z) 0 0 (Matrix.fromBlocks 1 0 0 (-1)) := by
    have h41 : (2 : ZMod 3) + 2 = 1 := rfl
    have h42 : -(2 : ZMod 3) + 2 = 0 := rfl
    have h43 : (2 : ZMod 3) + -2 = 0 := rfl
    have h44 : -(2 : ZMod 3) + -2 = -1 := rfl
    ext s t
    rcases s with l | i | i <;> rcases t with l' | j | j <;>
      simp [Mod3.gram, u, dot3_apply, dotProduct_add, add_dotProduct, dotProduct_sub,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, hyy, hzy, hyz, hzw, hwz, hyw, hwy, hww,
        Matrix.one_apply] <;>
      (try split_ifs) <;> simp_all [h41, h42, h43, h44, ← sub_eq_add_neg]
  have hdet : (Mod3.gram dot3 u).det = (Mod3.gram dot3 z).det * (-1) ^ k := by
    rw [hG, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      Matrix.det_neg, Matrix.det_one, Fintype.card_fin, one_mul, mul_one]
  have hsq : IsSquare (Mod3.gram dot3 u).det := by
    have e : X ≃ Fin r ⊕ (Fin k ⊕ Fin k) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_sum, hcard]; ring)
    exact det_gram_isSquare e dot3 LinearMap.id (fun v w => dot3_apply v w) u
  rw [hdet, mul_comm] at hsq
  exact hsq

/-! ### From `G|_{1^⊥}` to `W = B(1^⊥)` -/

variable {E L0 : Type*} [Fintype E] [DecidableEq E] [Fintype L0]

/-- `B` over `𝔽₃`. -/
def Bz (B : X → E → ℕ) : Matrix X E (ZMod 3) := Matrix.of fun x e => ((B x e : ℕ) : ZMod 3)

/-- `ψ = B` restricted to `1^⊥`. -/
noncomputable def psi (B : X → E → ℕ) : onePerp E →ₗ[ZMod 3] (X → ZMod 3) :=
  Matrix.mulVecLin (Bz B) ∘ₗ (onePerp E).subtype

/-- `W = B(1^⊥)`. -/
noncomputable def Wsp (B : X → E → ℕ) : Submodule (ZMod 3) (X → ZMod 3) :=
  LinearMap.range (psi B)

omit [DecidableEq X] in
lemma form_eq_dot (B : X → E → ℕ) (x y : onePerp E) :
    form B x y = psi B x ⬝ᵥ psi B y := by
  have hG : G B = (Bz B)ᵀ * Bz B := by
    ext e e'
    simp [G, Bz, Matrix.mul_apply]
  rw [form_apply, hG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

omit [Fintype X] [DecidableEq X] [DecidableEq E] in
lemma psi_mem (B : X → E → ℕ) (x : onePerp E) : psi B x ∈ Wsp B := ⟨x, rfl⟩

/-- A basis of `1^⊥` modulo the radical of `G|_{1^⊥}` maps to a basis of `W` modulo `W ∩ W^⊥`,
with the same Gram matrix. -/
theorem transfer (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) {m : ℕ} (x : Fin m → onePerp E)
    (hspan : Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form B) = ⊤)
    (hind : ∀ c : Fin m → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (form B) → c = 0) :
    Submodule.span (ZMod 3) (Set.range (psi B ∘ x)) ⊔ (Wsp B ⊓ dot3.orthogonal (Wsp B)) =
        Wsp B ∧
      (∀ c : Fin m → ZMod 3, (∑ i, c i • (psi B ∘ x) i) ∈ dot3.orthogonal (Wsp B) → c = 0) ∧
      Mod3.gram dot3 (psi B ∘ x) = Mod3.gram (form B) x := by
  -- `ψ s ∈ W^⊥` iff `s` is in the radical
  have hrad : ∀ s, psi B s ∈ dot3.orthogonal (Wsp B) → s ∈ LinearMap.ker (form B) := by
    intro s hs
    rw [LinearMap.mem_ker]
    ext t
    rw [form_eq_dot, dotProduct_comm]
    exact orth_dot (psi_mem B t) hs
  have hrad' : ∀ s ∈ LinearMap.ker (form B), psi B s ∈ dot3.orthogonal (Wsp B) := by
    intro s hs
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro n ⟨t, rfl⟩
    rw [dot3_apply, ← form_eq_dot, form_symm f B hL hF2 hdiag, LinearMap.mem_ker.mp hs]
    rfl
  refine ⟨le_antisymm (sup_le ?_ inf_le_left) ?_, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact psi_mem B (x i)
  · rintro _ ⟨s, rfl⟩
    have hs : s ∈ Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form B) :=
      hspan ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
    rw [map_add]
    refine Submodule.add_mem_sup ?_ ⟨psi_mem B b, hrad' b hb⟩
    have : psi B a ∈ (Submodule.span (ZMod 3) (Set.range x)).map (psi B) :=
      Submodule.mem_map_of_mem ha
    rwa [Submodule.map_span, ← Set.range_comp] at this
  · intro c hc
    apply hind c
    apply hrad
    simpa [map_sum, map_smul] using hc
  · ext i j
    simp [Mod3.gram, dot3_apply, form_eq_dot]

/-- Corollary `o5W19`, first part: if `|X| = 27` and `r = 13`, `W` is not coisotropic. -/
theorem not_coisotropic (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (hr : formRank (form B) = 13) :
    ¬ dot3.orthogonal (Wsp B) ≤ Wsp B := by
  intro hco
  obtain ⟨x, hspan, hind⟩ := exists_basis_mod_rad (form B) hr
  have hdet := det_gram_eq_one f B hL hF2 hdiag x hspan hind
  obtain ⟨h1, h2, h3⟩ := transfer f B hL hF2 hdiag x hspan hind
  have hinf : Wsp B ⊓ dot3.orthogonal (Wsp B) = dot3.orthogonal (Wsp B) := inf_eq_right.mpr hco
  rw [hinf] at h1
  obtain ⟨hc, hsq⟩ := hyperbolic (Wsp B) hco (psi B ∘ x) (fun i => psi_mem B (x i)) h1 h2
  rw [h3, hdet, mul_one] at hsq
  have hk : finrank (ZMod 3) (dot3.orthogonal (Wsp B)) = 7 := by omega
  rw [hk] at hsq
  obtain ⟨b, hb⟩ := hsq
  revert b
  decide

/-- Corollary `o5W19`, second part: if `|X| = 27` and `r = 13`, `dim B(1^⊥) ≤ 19`. -/
theorem finrank_W_le (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (hr : formRank (form B) = 13) :
    finrank (ZMod 3) (Wsp B) ≤ 19 := by
  obtain ⟨x, hspan, hind⟩ := exists_basis_mod_rad (form B) hr
  obtain ⟨h1, h2, -⟩ := transfer f B hL hF2 hdiag x hspan hind
  have hdim := finrank_eq_of_basis_mod (Wsp B) _ (psi B ∘ x) h1
    (fun c hc => h2 c (Submodule.mem_inf.mp hc).2)
  have hsum := finrank_add_finrank_orth (Wsp B)
  have hlt : Wsp B ⊓ dot3.orthogonal (Wsp B) < dot3.orthogonal (Wsp B) := by
    refine lt_of_le_of_ne inf_le_right fun h => ?_
    exact not_coisotropic f B hL hX hF2 hdiag hr (h ▸ inf_le_left)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

end Cois

/-! ### For the data of `W28.lean` -/

namespace O5Data

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq E] [DecidableEq X]

/-- Corollary `o5W19` for `O5Data`: if `r = 13`, `W = B(1^⊥)` is not coisotropic. -/
theorem not_coisotropic (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27) (hr : Mod3.formRank (Mod3.form D.B) = 13) :
    ¬ Cois.dot3.orthogonal (Cois.Wsp D.B) ≤ Cois.Wsp D.B :=
  Cois.not_coisotropic D.f D.B hL hX D.F2 D.diag hr

/-- Corollary `o5W19` for `O5Data`: if `r = 13`, `dim B(1^⊥) ≤ 19`. -/
theorem finrank_W_le (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27) (hr : Mod3.formRank (Mod3.form D.B) = 13) :
    finrank (ZMod 3) (Cois.Wsp D.B) ≤ 19 :=
  Cois.finrank_W_le D.f D.B hL hX D.F2 D.diag hr

end O5Data

end Order5
end Plane18

