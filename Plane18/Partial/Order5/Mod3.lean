import Plane18.Partial.Order5.W28

/-!
# Order-5 collineations: the form `BᵀB` modulo `3`

Paper `plane18-collineation-groups/paper/main.tex`, paragraph "The form `BᵀB` modulo `3`",
Proposition `o5mod3` (working notes `code18/theory/bdisc/NOTES.md`).

Setting: `E` the orbits of exterior lines, `L0` the lines of `π₀` (`|L0| = 13`), `X` the free
point orbits, `f e L ∈ {0,1,2}` the words (identified with `𝔽₃` via `Fin.val`), `B` the
non-negative integer matrix with (F2) `a(e,e') + (BᵀB)_{ee'} = 5` for `e ≠ e'` and diagonal
`(BᵀB)_{ee} = 10` (column entries `2,2,1,1`, (F3)).

* `Mod3.gram_mod3` : over `𝔽₃`, `G = J + u 1ᵀ + 1 uᵀ + F Fᵀ`, `u_e = f_e · f_e`.
* `Mod3.form_eq` : on `1^⊥ = {x : Σ x_e = 0}`, `xᵀ G y = (Fᵀx) · (Fᵀy)`.
* `Mod3.formRank_le` : the rank `r` of `G|_{1^⊥}` (dimension of `1^⊥` modulo the radical) is `≤ 13`.
* `Mod3.det_gram_eq_one` : if `r = 13`, the Gram determinant of every family of `13` vectors of
  `1^⊥` whose images form a basis of `1^⊥ / rad` is `1`, i.e. `disc G|_{1^⊥} = 1`;
  `Mod3.exists_basis_mod_rad` : such a family exists.

General linear algebra (any field `K`, any finite-dimensional `V`), used above:
`formRank_le_of_eq_dot`, `det_gram_isSquare`, `det_gram_ne_zero`, `exists_basis_mod_rad`.

Discriminant convention: `disc` is the square class of the Gram determinant of the induced
non-degenerate form on `V / rad`; a basis of `V / rad` is represented by a family `x` with
`span x ⊔ rad = ⊤` and `Σ cᵢ xᵢ ∈ rad → c = 0`, and the Gram determinant of the induced form in
that basis is `det (β (xᵢ) (xⱼ))`.

`O5Data.form_eq`, `O5Data.formRank_le`, `O5Data.det_gram_eq_one`: the same for the data of
`W28.lean` (diagonal value from (F3)); `|L0| = 13` is taken as a hypothesis there.
-/

open Finset Module Matrix

namespace Plane18
namespace Order5
namespace Mod3

/-! ### General linear algebra -/

section General

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The rank of a bilinear form: the dimension of `V` modulo the (left) radical. -/
noncomputable def formRank (β : LinearMap.BilinForm K V) : ℕ :=
  finrank K (V ⧸ LinearMap.ker β)

/-- Gram matrix of a family. -/
def gram {κ : Type*} (β : LinearMap.BilinForm K V) (x : κ → V) : Matrix κ κ K :=
  Matrix.of fun i j => β (x i) (x j)

/-- If `β v w = φ v · φ w` with `φ : V → K^ι`, the rank of `β` is at most `|ι|`. -/
theorem formRank_le_of_eq_dot [FiniteDimensional K V] {ι : Type*} [Fintype ι] (β : LinearMap.BilinForm K V)
    (φ : V →ₗ[K] (ι → K)) (h : ∀ v w, β v w = φ v ⬝ᵥ φ w) :
    formRank β ≤ Fintype.card ι := by
  have hker : LinearMap.ker φ ≤ LinearMap.ker β := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext w
    simp [h, hv]
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker β)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hker
  have h4 : finrank K (LinearMap.range φ) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card K).le
  unfold formRank
  omega

/-- If `β v w = φ v · φ w` with `φ : V → K^ι` and `ι ≃ κ`, the Gram determinant of every family
indexed by `κ` is a square. -/
theorem det_gram_isSquare {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (β : LinearMap.BilinForm K V) (φ : V →ₗ[K] (ι → K)) (h : ∀ v w, β v w = φ v ⬝ᵥ φ w)
    (x : κ → V) : IsSquare (gram β x).det := by
  let M : Matrix κ κ K := Matrix.of fun i j => φ (x j) (e.symm i)
  have hG : gram β x = Mᵀ * M := by
    ext i j
    simp only [gram, Matrix.of_apply, h, Matrix.mul_apply, Matrix.transpose_apply, M,
      dotProduct]
    exact (e.symm.sum_comp (fun l => φ (x i) l * φ (x j) l)).symm
  refine ⟨M.det, ?_⟩
  rw [hG, Matrix.det_mul, Matrix.det_transpose]

/-- The Gram determinant of a family that is a basis modulo the radical of a symmetric form is
non-zero. -/
theorem det_gram_ne_zero {m : ℕ} (β : LinearMap.BilinForm K V) (hs : ∀ v w, β v w = β w v)
    (x : Fin m → V) (hspan : Submodule.span K (Set.range x) ⊔ LinearMap.ker β = ⊤)
    (hind : ∀ c : Fin m → K, (∑ i, c i • x i) ∈ LinearMap.ker β → c = 0) :
    (gram β x).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set v := ∑ j, c j • x j with hv
  have hxi : ∀ i, β (x i) v = 0 := by
    intro i
    have := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Pi.zero_apply] at this
    rw [hv, map_sum]
    simpa [map_smul, mul_comm] using this
  have hspanv : ∀ a ∈ Submodule.span K (Set.range x), β a v = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hxi i
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul r y _ hy => simp [hy]
  have hall : ∀ w, β w v = 0 := by
    intro w
    have hw : w ∈ Submodule.span K (Set.range x) ⊔ LinearMap.ker β := hspan ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    rw [LinearMap.mem_ker] at hb
    simp [hspanv a ha, hb]
  have hvk : v ∈ LinearMap.ker β := by
    rw [LinearMap.mem_ker]
    ext w
    rw [hs]
    exact hall w
  exact hc0 (hind c hvk)

/-- If the rank is `m`, there is a family of `m` vectors that is a basis modulo the radical. -/
theorem exists_basis_mod_rad [FiniteDimensional K V] {m : ℕ} (β : LinearMap.BilinForm K V) (hr : formRank β = m) :
    ∃ x : Fin m → V, Submodule.span K (Set.range x) ⊔ LinearMap.ker β = ⊤ ∧
      ∀ c : Fin m → K, (∑ i, c i • x i) ∈ LinearMap.ker β → c = 0 := by
  let b := Module.finBasisOfFinrankEq K (V ⧸ LinearMap.ker β) hr
  choose x hx using fun i => Submodule.Quotient.mk_surjective (LinearMap.ker β) (b i)
  have hmk : ∀ c : Fin m → K, (LinearMap.ker β).mkQ (∑ i, c i • x i) = ∑ i, c i • b i := by
    intro c
    simp [map_sum, hx]
  refine ⟨x, ?_, ?_⟩
  · rw [eq_top_iff]
    intro w _
    rw [Submodule.mem_sup]
    let s := ∑ i, b.repr (Submodule.Quotient.mk w) i • x i
    refine ⟨s, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩), w - s, ?_, by abel⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have := hmk fun i => b.repr (Submodule.Quotient.mk w) i
    rw [Submodule.mkQ_apply] at this
    rw [this]
    exact (b.sum_repr _).symm
  · intro c hc
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hmk] at hc
    exact funext fun i => (Fintype.linearIndependent_iff.mp b.linearIndependent) c hc i

end General

/-! ### The identity modulo `3` -/

section Mod3

variable {E L0 X : Type*} [Fintype E] [Fintype L0] [Fintype X]

/-- The words as vectors over `𝔽₃` (labels `0,1,2` identified with `𝔽₃`). -/
def F (f : E → L0 → Fin 3) (e : E) (L : L0) : ZMod 3 := ((f e L : ℕ) : ZMod 3)

/-- `u_e = f_e · f_e`. -/
def u (f : E → L0 → Fin 3) (e : E) : ZMod 3 := ∑ L, F f e L * F f e L

/-- `G = BᵀB` reduced modulo `3`. -/
def G (B : X → E → ℕ) : Matrix E E (ZMod 3) :=
  Matrix.of fun e e' => ((∑ x, B x e * B x e' : ℕ) : ZMod 3)

lemma indicator_eq (s t : Fin 3) :
    (if s = t then 1 else 0 : ZMod 3) = 1 - (((s : ℕ) : ZMod 3) - ((t : ℕ) : ZMod 3)) ^ 2 := by
  revert s t
  decide

omit [Fintype E] in
lemma agree_cast (f : E → L0 → Fin 3) (e e' : E) :
    ((agree f e e' : ℕ) : ZMod 3) =
      (Fintype.card L0 : ZMod 3) - u f e - u f e' + 2 * ∑ L, F f e L * F f e' L := by
  classical
  have : ((agree f e e' : ℕ) : ZMod 3) = ∑ L, (if f e L = f e' L then 1 else 0 : ZMod 3) := by
    simp only [agree, Finset.card_filter]
    push_cast
    rfl
  rw [this]
  simp_rw [indicator_eq]
  calc ∑ L, (1 - (F f e L - F f e' L) ^ 2)
      = ∑ L, (1 - F f e L * F f e L - F f e' L * F f e' L + 2 * (F f e L * F f e' L)) :=
        Finset.sum_congr rfl fun L _ => by ring
    _ = _ := by
        simp [u, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

omit [Fintype E] in
/-- Proposition `o5mod3`, first step: `G ≡ J + u 1ᵀ + 1 uᵀ + F Fᵀ (mod 3)`. -/
theorem gram_mod3 (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (e e' : E) :
    G B e e' = 1 + u f e + u f e' + ∑ L, F f e L * F f e' L := by
  simp only [G, Matrix.of_apply]
  have h3 : (3 : ZMod 3) = 0 := rfl
  by_cases h : e = e'
  · subst h
    rw [hdiag]
    simp only [u]
    push_cast
    linear_combination (3 - ∑ L, F f e L * F f e L) * h3
  · have hc := congrArg (fun n : ℕ => (n : ZMod 3)) (hF2 e e' h)
    simp only [Nat.cast_add] at hc
    rw [agree_cast, hL] at hc
    push_cast at hc ⊢
    linear_combination hc + (-3 - ∑ L, F f e L * F f e' L) * h3

/-- `1^⊥ = {x : Σ_e x_e = 0}`. -/
def onePerp (E : Type*) [Fintype E] : Submodule (ZMod 3) (E → ZMod 3) where
  carrier := {x | ∑ e, x e = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hx, mul_zero]

variable [DecidableEq E]

/-- The form `(x, y) ↦ xᵀ G y` on `1^⊥`. -/
noncomputable def form (B : X → E → ℕ) : LinearMap.BilinForm (ZMod 3) (onePerp E) :=
  (Matrix.toBilin' (G B)).compl₁₂ (onePerp E).subtype (onePerp E).subtype

/-- `Fᵀ` restricted to `1^⊥`. -/
noncomputable def Ft (f : E → L0 → Fin 3) : onePerp E →ₗ[ZMod 3] (L0 → ZMod 3) :=
  (Matrix.mulVecLin (Matrix.of (F f)).transpose) ∘ₗ (onePerp E).subtype

lemma form_apply (B : X → E → ℕ) (x y : onePerp E) :
    form B x y = (x : E → ZMod 3) ⬝ᵥ (G B *ᵥ (y : E → ZMod 3)) := by
  simp [form, Matrix.toBilin'_apply']

/-- Proposition `o5mod3`: on `1^⊥`, `xᵀ G y = (Fᵀx) · (Fᵀy)`. -/
theorem form_eq (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (x y : onePerp E) :
    form B x y = Ft f x ⬝ᵥ Ft f y := by
  set a : E → ZMod 3 := (x : E → ZMod 3) with ha
  set b : E → ZMod 3 := (y : E → ZMod 3) with hb
  have hx : ∑ e, a e = 0 := x.property
  have hy : ∑ e, b e = 0 := y.property
  have lhs : form B x y = ∑ i, ∑ j, a i * (G B i j * b j) := by
    rw [form_apply]
    simp [dotProduct, mulVec, Finset.mul_sum, ha, hb]
  have rhs : Ft f x ⬝ᵥ Ft f y = ∑ L, (∑ i, F f i L * a i) * (∑ j, F f j L * b j) := by
    simp [Ft, dotProduct, mulVec, ha, hb]
  have key : ∀ i j, a i * (G B i j * b j) =
      a i * b j + (a i * u f i) * b j + a i * (u f j * b j) +
        ∑ L, (F f i L * a i) * (F f j L * b j) := by
    intro i j
    have : ∑ L, (F f i L * a i) * (F f j L * b j) = a i * (∑ L, F f i L * F f j L) * b j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun L _ => by ring
    rw [this, gram_mod3 f B hL hF2 hdiag]
    ring
  rw [lhs, rhs]
  calc ∑ i, ∑ j, a i * (G B i j * b j)
      = ∑ i, ∑ j, ∑ L, (F f i L * a i) * (F f j L * b j) := by
        simp only [key, Finset.sum_add_distrib]
        rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hx, hy]
        simp
    _ = ∑ i, ∑ L, ∑ j, (F f i L * a i) * (F f j L * b j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ L, ∑ i, ∑ j, (F f i L * a i) * (F f j L * b j) := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul_sum]

lemma form_symm (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (x y : onePerp E) :
    form B x y = form B y x := by
  rw [form_eq f B hL hF2 hdiag, form_eq f B hL hF2 hdiag, dotProduct_comm]

/-- Proposition `o5mod3`: `r ≤ 13`. -/
theorem formRank_le (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) : formRank (form B) ≤ 13 :=
  hL ▸ formRank_le_of_eq_dot (form B) (Ft f) (form_eq f B hL hF2 hdiag)

lemma eq_one_of_isSquare_ne_zero {a : ZMod 3} (h : IsSquare a) (h0 : a ≠ 0) : a = 1 := by
  obtain ⟨b, rfl⟩ := h
  revert b h0
  decide

/-- Proposition `o5mod3`: if `r = 13`, `disc G|_{1^⊥} = 1`: the Gram determinant of every family of
`13` vectors of `1^⊥` that is a basis modulo the radical equals `1`. -/
theorem det_gram_eq_one (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (x : Fin 13 → onePerp E)
    (hspan : Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form B) = ⊤)
    (hind : ∀ c : Fin 13 → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (form B) → c = 0) :
    (gram (form B) x).det = 1 :=
  eq_one_of_isSquare_ne_zero
    (det_gram_isSquare (Fintype.equivFinOfCardEq hL) (form B) (Ft f) (form_eq f B hL hF2 hdiag) x)
    (det_gram_ne_zero (form B) (form_symm f B hL hF2 hdiag) x hspan hind)

end Mod3

end Mod3

/-! ### For the data of `W28.lean` -/

namespace O5Data

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]

open Classical in
/-- The diagonal value `(BᵀB)_{ee} = 10` from (F3). -/
theorem diag (D : O5Data P0 L0 E X) (e : E) : ∑ x, D.B x e * D.B x e = 10 := by
  have hcol := D.F3_col e
  have hle : ∀ x, D.B x e ≤ 2 := fun x => (D.F3_row x).1 e
  have : ∀ x, D.B x e * D.B x e =
      4 * (if D.B x e = 2 then 1 else 0) + (if D.B x e = 1 then 1 else 0) := by
    intro x
    have := hle x
    interval_cases h : D.B x e <;> simp
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.card_filter, ← Finset.card_filter, hcol.1, hcol.2]
  rfl

theorem formRank_le [DecidableEq E] (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) :
    Mod3.formRank (Mod3.form D.B) ≤ 13 :=
  Mod3.formRank_le D.f D.B hL D.F2 D.diag

theorem form_eq [DecidableEq E] (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) (x y : Mod3.onePerp E) :
    Mod3.form D.B x y = Mod3.Ft D.f x ⬝ᵥ Mod3.Ft D.f y :=
  Mod3.form_eq D.f D.B hL D.F2 D.diag x y

/-- Proposition `o5mod3` for `O5Data`: if `r = 13`, a basis of `1^⊥ / rad` exists, and every such
basis has Gram determinant `1`. -/
theorem det_gram_eq_one [DecidableEq E] (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13)
    (hr : Mod3.formRank (Mod3.form D.B) = 13) :
    (∃ x : Fin 13 → Mod3.onePerp E,
      Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (Mod3.form D.B) = ⊤ ∧
      ∀ c : Fin 13 → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (Mod3.form D.B) → c = 0) ∧
    ∀ x : Fin 13 → Mod3.onePerp E,
      Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (Mod3.form D.B) = ⊤ →
      (∀ c : Fin 13 → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (Mod3.form D.B) → c = 0) →
      (Mod3.gram (Mod3.form D.B) x).det = 1 :=
  ⟨Mod3.exists_basis_mod_rad _ hr,
    fun x hs hi => Mod3.det_gram_eq_one D.f D.B hL D.F2 D.diag x hs hi⟩

end O5Data

end Order5
end Plane18
