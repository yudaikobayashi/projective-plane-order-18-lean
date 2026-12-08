import Plane18.Partial.Order5.Mod3

/-!
# Order-5 collineations: a criterion on `B` (Proposition `o5crit`)

Paper `plane18-collineation-groups/paper/main.tex`, paragraph "A criterion on `B`",
Proposition `o5crit`.

`Y` is the `E × (L0 × Fin 3)` incidence matrix of the words and the coordinate values,
`Y_{e,(L,s)} = [f e L = s]`, over `ℚ`; `A = Y Yᵀ`. `K ⊆ ℚ^{L0 × Fin 3}` is the space of vectors
`z` with `z (L,s) = α L` for all `s` and `Σ_L α L = 0`, and `PiK` the matrix
`(PiK)_{(L,s),(L',s')} = [L = L']/3 - 1/39`.

* `PiK_symm`, `PiK_mul_PiK`, `PiK_mulVec_mem`, `PiK_mulVec_of_mem`: `PiK` is the orthogonal
  projection onto `K` (symmetric, idempotent, image in `K`, identity on `K`), `|L0| = 13`.
* `crit_a` (part (a)): if `|L0| = 13`, `|E| = 27` and `A = Y Yᵀ` is nonsingular, then
  `Yᵀ A⁻¹ Y = 1 - PiK` and `ker Y = K`.
* `crit_a_values`: the three values `9/13`, `-4/13`, `1/39` of `1_Sᵀ A⁻¹ 1_T`.
* `crit_b` (part (b), linear-algebra core): if `A` is symmetric, nonsingular, `A 1 = 117 · 1`,
  `|L0| = 13`, `|E| = 27`, and words `f'` have classes of size `9` with `1_Sᵀ A⁻¹ 1_S = 9/13`
  and `1_Sᵀ A⁻¹ 1_T = 1/39` for `S`, `T` in different coordinates, then `Y' Y'ᵀ = A`.
* `O5Data.gram_eq`: for `O5Data`, `Y Yᵀ = 18 I + 5 J - BᵀB` (by (F2) and (F3)).
* `O5Data.crit_a`, `O5Data.crit_a_values`: part (a) for `O5Data` (nonsingularity of
  `18 I + 5 J - BᵀB` as hypothesis).
* `O5Data.crit_b`: part (b): for `B` with (F3) (`F3_row`, `F3_col`), words `f'` with (F1) and
  the stated values satisfy (F2) with `B`. (F4) is not part of `O5Data` and is not treated.

Proof of `Yᵀ A⁻¹ Y = 1 - PiK`: `P = Yᵀ A⁻¹ Y` and `1 - PiK` are idempotent, `P PiK = PiK P = 0`,
so `R = (1 - PiK) - P` is idempotent with trace `(39 - 12) - 27 = 0`, hence `R = 0`
(`IsIdempotentElem.eq_zero_of_trace_eq_zero`); this replaces the paper's rank count.
In (b), `N = A⁻¹ Y' Y'ᵀ` is idempotent with trace `tr(1 - PiK) = 27 = |E|`, so `N = 1`
(this replaces the paper's rank argument for `Y'`).
-/

open Finset Matrix

namespace Plane18
namespace Order5
namespace Crit

/-! ### Idempotent matrices -/

lemma eq_zero_of_idem_trace {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℚ)
    (h : M * M = M) (ht : M.trace = 0) : M = 0 := by
  have hi : IsIdempotentElem (Matrix.toLin' M) := by
    show Matrix.toLin' M * Matrix.toLin' M = Matrix.toLin' M
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi (by rw [Matrix.trace_toLin'_eq]; exact ht)
  exact Matrix.toLin'.injective (by rw [h0, map_zero])

variable {E L0 : Type*} [Fintype E] [Fintype L0] [DecidableEq E] [DecidableEq L0]

/-- The incidence matrix of words and coordinate values. -/
def Y (f : E → L0 → Fin 3) : Matrix E (L0 × Fin 3) ℚ :=
  Matrix.of fun e p => if f e p.1 = p.2 then 1 else 0

/-- `(PiK)_{(L,s),(L',s')} = [L = L']/3 - 1/39`. -/
def PiK : Matrix (L0 × Fin 3) (L0 × Fin 3) ℚ :=
  Matrix.of fun p q => (if p.1 = q.1 then 1 / 3 else 0) - 1 / 39

/-- The space `K`: `z (L,s) = α L` for all `s`, with `Σ_L α L = 0`. -/
def InK (z : L0 × Fin 3 → ℚ) : Prop :=
  ∃ α : L0 → ℚ, ∑ L, α L = 0 ∧ ∀ L s, z (L, s) = α L

omit [Fintype E] [DecidableEq E] [DecidableEq L0] in
lemma sum_Y (f : E → L0 → Fin 3) (e : E) (g : L0 × Fin 3 → ℚ) :
    ∑ q, Y f e q * g q = ∑ L, g (L, f e L) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun L _ => ?_
  simp [Y, ite_mul]

lemma sum_ite_one (L' : L0) : ∑ L : L0, (if L = L' then (1 / 3 : ℚ) else 0) = 1 / 3 := by
  simp

omit [Fintype E] [DecidableEq E] in
lemma Y_mul_PiK (f : E → L0 → Fin 3) (hL : Fintype.card L0 = 13) :
    Y f * (PiK : Matrix (L0 × Fin 3) _ ℚ) = 0 := by
  ext e q
  rw [Matrix.mul_apply, sum_Y]
  simp only [PiK, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    hL, Matrix.zero_apply]
  rw [Finset.sum_ite_eq']
  simp
  norm_num

omit [Fintype L0] in
lemma PiK_symm : (PiK : Matrix (L0 × Fin 3) _ ℚ)ᵀ = PiK := by
  ext p q
  simp only [PiK, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : p.1 = q.1
  · simp [h]
  · simp [h, Ne.symm h]

lemma PiK_mul_PiK (hL : Fintype.card L0 = 13) :
    (PiK : Matrix (L0 × Fin 3) _ ℚ) * PiK = PiK := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [PiK, Matrix.of_apply]
  simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_sub_distrib]
  by_cases h : p.1 = q.1
  · simp [h, Finset.sum_ite_eq, Finset.sum_ite_eq', hL]
    norm_num
  · simp [h, Finset.sum_ite_eq, Finset.sum_ite_eq', hL]
    norm_num

lemma trace_PiK (hL : Fintype.card L0 = 13) : (PiK : Matrix (L0 × Fin 3) _ ℚ).trace = 12 := by
  simp [Matrix.trace, PiK, Fintype.card_prod, hL]
  norm_num

lemma PiK_mulVec_mem (hL : Fintype.card L0 = 13) (z : L0 × Fin 3 → ℚ) :
    InK ((PiK : Matrix (L0 × Fin 3) _ ℚ) *ᵥ z) := by
  refine ⟨fun L => (1 / 3) * ∑ s, z (L, s) - (1 / 39) * ∑ q, z q, ?_, fun L s => ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hL,
      ← Fintype.sum_prod_type']
    simp only [Prod.mk.eta, nsmul_eq_mul]
    ring
  · simp only [Matrix.mulVec, dotProduct, PiK, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type (fun x => if L = x.1 then 1 / 3 * z x else 0)]
    simp [Finset.sum_ite_eq, Finset.mul_sum]

lemma PiK_mulVec_of_mem {z : L0 × Fin 3 → ℚ} (hz : InK z) :
    (PiK : Matrix (L0 × Fin 3) _ ℚ) *ᵥ z = z := by
  obtain ⟨α, hα, hz⟩ := hz
  ext ⟨L, s⟩
  simp only [Matrix.mulVec, dotProduct, PiK, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [hz, Finset.sum_ite_eq]
  simp [← Finset.mul_sum, hα]

/-! ### Part (a) -/

/-- Proposition `o5crit` (a): `Yᵀ A⁻¹ Y = I - Π_K` and `ker Y = K`, for `A = Y Yᵀ` nonsingular. -/
theorem crit_a (f : E → L0 → Fin 3) (hL : Fintype.card L0 = 13) (hE : Fintype.card E = 27)
    (hA : IsUnit (Y f * (Y f)ᵀ).det) :
    (Y f)ᵀ * (Y f * (Y f)ᵀ)⁻¹ * Y f = 1 - PiK ∧
      ∀ z, Y f *ᵥ z = 0 ↔ InK z := by
  set A := Y f * (Y f)ᵀ with hAdef
  set P := (Y f)ᵀ * A⁻¹ * Y f with hP
  have hYP := Y_mul_PiK f hL
  have hPY : (PiK : Matrix (L0 × Fin 3) _ ℚ) * (Y f)ᵀ = 0 := by
    rw [← PiK_symm, ← Matrix.transpose_mul, hYP, Matrix.transpose_zero]
  have hPP : P * P = P := by
    calc P * P = (Y f)ᵀ * A⁻¹ * (Y f * (Y f)ᵀ) * A⁻¹ * Y f := by
          simp only [hP, Matrix.mul_assoc]
      _ = P := by rw [← hAdef, Matrix.mul_assoc _ A, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
  have hPPi : P * PiK = 0 := by rw [hP, Matrix.mul_assoc, hYP, Matrix.mul_zero]
  have hPiP : PiK * P = 0 := by rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPY,
    Matrix.zero_mul, Matrix.zero_mul]
  have hQQ : ((1 : Matrix (L0 × Fin 3) _ ℚ) - PiK) * (1 - PiK) = 1 - PiK := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, PiK_mul_PiK hL]; simp
  have h1 : (1 - PiK) * P = P := by rw [Matrix.sub_mul, hPiP]; simp
  have h2 : P * (1 - PiK) = P := by rw [Matrix.mul_sub, hPPi]; simp
  set Q : Matrix (L0 × Fin 3) _ ℚ := 1 - PiK with hQ
  clear_value Q
  have htrP : P.trace = 27 := by
    rw [hP, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← hAdef,
      Matrix.nonsing_inv_mul _ hA, Matrix.trace_one, hE]; norm_num
  have hR : Q - P = 0 := by
    apply eq_zero_of_idem_trace
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ, h1, h2, hPP]; abel
    · rw [hQ, Matrix.trace_sub, Matrix.trace_sub, trace_PiK hL, htrP, Matrix.trace_one,
        Fintype.card_prod, hL]; norm_num
  have hPeq : P = Q := (sub_eq_zero.mp hR).symm
  refine ⟨hPeq, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have h0 : P *ᵥ z = 0 := by
      rw [hP, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    rw [hPeq, hQ, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
    rw [h0]
    exact PiK_mulVec_mem hL z
  · obtain ⟨α, hα, hz⟩ := hz
    ext e
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_Y]
    simp [hz, hα]

/-- The indicator vector of `S_{L,s} = {e : f e L = s}` (the column `(L,s)` of `Y`). -/
def ind (f : E → L0 → Fin 3) (L : L0) (s : Fin 3) : E → ℚ := fun e => if f e L = s then 1 else 0

omit [DecidableEq E] [Fintype L0] [DecidableEq L0] in
lemma ind_dot (f : E → L0 → Fin 3) (M : Matrix E E ℚ) (L L' : L0) (s s' : Fin 3) :
    ind f L s ⬝ᵥ (M *ᵥ ind f L' s') = ((Y f)ᵀ * M * Y f) (L, s) (L', s') := by
  simp only [ind, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Y,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Proposition `o5crit` (a), the displayed values of `1_{S_{L,s}}ᵀ A⁻¹ 1_{S_{L',s'}}`. -/
theorem crit_a_values (f : E → L0 → Fin 3) (hL : Fintype.card L0 = 13) (hE : Fintype.card E = 27)
    (hA : IsUnit (Y f * (Y f)ᵀ).det) (L L' : L0) (s s' : Fin 3) :
    ind f L s ⬝ᵥ ((Y f * (Y f)ᵀ)⁻¹ *ᵥ ind f L' s') =
      if L = L' then (if s = s' then 9 / 13 else -4 / 13) else 1 / 39 := by
  rw [ind_dot, (crit_a f hL hE hA).1]
  simp only [Matrix.sub_apply, Matrix.one_apply, PiK, Matrix.of_apply, Prod.mk.injEq]
  by_cases h : L = L'
  · by_cases h' : s = s' <;> simp [h, h'] <;> norm_num
  · simp [h]

/-! ### Part (b) -/

omit [DecidableEq E] [Fintype E] [Fintype L0] [DecidableEq L0] in
lemma sum_ind (f : E → L0 → Fin 3) (L : L0) : ∑ s, ind f L s = fun _ => 1 := by
  ext e
  simp [ind, Finset.sum_apply]

/-- Proposition `o5crit` (b), linear-algebra core: the values on the classes force `Y' Y'ᵀ = A`. -/
theorem crit_b (A : Matrix E E ℚ) (hAs : Aᵀ = A) (hAi : IsUnit A.det)
    (hA1 : A *ᵥ (fun _ => 1) = fun _ => 117) (hL : Fintype.card L0 = 13)
    (hE : Fintype.card E = 27) (f : E → L0 → Fin 3)
    (h9 : ∀ L s, (univ.filter fun e => f e L = s).card = 9)
    (hdiag : ∀ L s, ind f L s ⬝ᵥ (A⁻¹ *ᵥ ind f L s) = 9 / 13)
    (hoff : ∀ L L' s s', L ≠ L' → ind f L s ⬝ᵥ (A⁻¹ *ᵥ ind f L' s') = 1 / 39) :
    Y f * (Y f)ᵀ = A := by
  set P := (Y f)ᵀ * A⁻¹ * Y f with hP
  have hinv1 : A⁻¹ *ᵥ (fun _ => (1 : ℚ)) = fun _ => 1 / 117 := by
    have : A⁻¹ *ᵥ (A *ᵥ fun _ => (1 / 117 : ℚ)) = fun _ => 1 / 117 := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAi, Matrix.one_mulVec]
    have h2 : (A *ᵥ fun _ => (1 / 117 : ℚ)) = fun _ => 1 := by
      have : (fun _ : E => (1 / 117 : ℚ)) = (1 / 117 : ℚ) • fun _ => 1 := by
        ext; simp
      rw [this, Matrix.mulVec_smul, hA1]; ext; simp
    rwa [h2] at this
  have hrow : ∀ L s, ∑ s', ind f L s ⬝ᵥ (A⁻¹ *ᵥ ind f L s') = 1 / 13 := by
    intro L s
    simp_rw [← dotProduct_sum, ← Matrix.mulVec_sum, sum_ind, hinv1]
    simp only [ind, dotProduct, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_const, h9]; norm_num
  have hsymm : ∀ L L' s s', ind f L s ⬝ᵥ (A⁻¹ *ᵥ ind f L' s') =
      ind f L' s' ⬝ᵥ (A⁻¹ *ᵥ ind f L s) := by
    intro L L' s s'
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hAs,
      dotProduct_comm]
  have hsame : ∀ L s s', s ≠ s' → ind f L s ⬝ᵥ (A⁻¹ *ᵥ ind f L s') = -4 / 13 := by
    intro L
    have r0 := hrow L 0; have r1 := hrow L 1; have r2 := hrow L 2
    simp only [Fin.sum_univ_three, hdiag] at r0 r1 r2
    have s01 := hsymm L L 0 1; have s02 := hsymm L L 0 2; have s12 := hsymm L L 1 2
    intro s s' hss
    fin_cases s <;> fin_cases s' <;> simp at hss <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at * <;> linarith
  have hPeq : P = 1 - PiK := by
    ext ⟨L, s⟩ ⟨L', s'⟩
    rw [hP, ← ind_dot]
    simp only [Matrix.sub_apply, Matrix.one_apply, PiK, Matrix.of_apply, Prod.mk.injEq]
    by_cases h : L = L'
    · subst h
      by_cases h' : s = s'
      · subst h'; simp [hdiag]; norm_num
      · simp [h', hsame L s s' h']; norm_num
    · simp [h, hoff L L' s s' h]
  set G := Y f * (Y f)ᵀ with hG
  set N := A⁻¹ * G with hN
  have hYQ : Y f * P = Y f := by
    rw [hPeq, Matrix.mul_sub, Y_mul_PiK f hL]; simp
  have hGAG : G * A⁻¹ * G = G := by
    calc G * A⁻¹ * G = (Y f * P) * (Y f)ᵀ := by simp only [hG, hP, Matrix.mul_assoc]
      _ = G := by rw [hYQ]
  have hNN : N * N = N := by
    calc N * N = A⁻¹ * (G * A⁻¹ * G) := by simp only [hN, Matrix.mul_assoc]
      _ = N := by rw [hGAG]
  have htr : N.trace = 27 := by
    have : N.trace = P.trace := by
      rw [hN, hG, hP, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [this, hPeq, Matrix.trace_sub, trace_PiK hL, Matrix.trace_one, Fintype.card_prod, hL]
    norm_num
  have h1N : (1 : Matrix E E ℚ) - N = 0 := by
    apply eq_zero_of_idem_trace
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hNN]; simp
    · rw [Matrix.trace_sub, Matrix.trace_one, htr, hE]; norm_num
  have hN1 : A⁻¹ * G = 1 := (sub_eq_zero.mp h1N).symm
  calc G = A * (A⁻¹ * G) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAi,
          Matrix.one_mul]
    _ = A := by rw [hN1, Matrix.mul_one]

end Crit

/-! ### For the data of `W28.lean` -/

namespace O5Data

open Crit

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq L0] [DecidableEq E]

/-- `18 I + 5 J - BᵀB` over `ℚ`. -/
def Amat (B : X → E → ℕ) : Matrix E E ℚ :=
  Matrix.of fun e e' => (if e = e' then 18 else 0) + 5 - ((∑ x, B x e * B x e' : ℕ) : ℚ)

omit [Fintype E] [DecidableEq E] [DecidableEq L0] in
lemma gram_apply (f : E → L0 → Fin 3) (e e' : E) :
    (Y f * (Y f)ᵀ) e e' = (agree f e e' : ℚ) := by
  classical
  rw [Matrix.mul_apply, sum_Y]
  simp only [Matrix.transpose_apply, Y, Matrix.of_apply, agree, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases h : f e L = f e' L <;> simp [h, eq_comm]

omit [Fintype E] [DecidableEq L0] in
/-- `A = Y Yᵀ` for words and `B` satisfying (F2) and the diagonal value `10` of (F3). -/
lemma gram_eq_of (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) [DecidableEq L0] :
    Y f * (Y f)ᵀ = Amat B := by
  ext e e'
  rw [gram_apply]
  simp only [Amat, Matrix.of_apply]
  by_cases h : e = e'
  · subst h
    have : agree f e e = 13 := by
      classical
      simp [agree, hL]
    rw [this, hdiag]; simp; norm_num
  · have := hF2 e e' h
    simp only [h, ite_false, zero_add]
    have h' : (agree f e e' : ℚ) = 5 - ((∑ x, B x e * B x e' : ℕ) : ℚ) := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast this
    exact h'

theorem gram_eq (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) :
    Y D.f * (Y D.f)ᵀ = Amat D.B :=
  gram_eq_of D.f D.B hL D.F2 D.diag

/-- Proposition `o5crit` (a) for `O5Data`. -/
theorem crit_a (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) (hA : IsUnit (Amat D.B).det) :
    (Y D.f)ᵀ * (Amat D.B)⁻¹ * Y D.f = 1 - PiK ∧ ∀ z, Y D.f *ᵥ z = 0 ↔ InK z := by
  rw [← D.gram_eq hL] at hA ⊢
  exact Crit.crit_a D.f hL D.card_E hA

/-- Proposition `o5crit` (a), the displayed values, for `O5Data`. -/
theorem crit_a_values (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13)
    (hA : IsUnit (Amat D.B).det) (L L' : L0) (s s' : Fin 3) :
    ind D.f L s ⬝ᵥ ((Amat D.B)⁻¹ *ᵥ ind D.f L' s') =
      if L = L' then (if s = s' then 9 / 13 else -4 / 13) else 1 / 39 := by
  rw [← D.gram_eq hL] at hA ⊢
  exact Crit.crit_a_values D.f hL D.card_E hA L L' s s'

omit [Fintype P0] [DecidableEq L0] in
/-- Row and column sums `6` from (F3) give `A 1 = 117 · 1` (with `|E| = 27`). -/
lemma Amat_mulVec_one (B : X → E → ℕ) (hE : Fintype.card E = 27)
    (hrow : ∀ x, ∑ e, B x e = 6) (hcol : ∀ e, ∑ x, B x e = 6) :
    Amat B *ᵥ (fun _ => 1) = fun _ => 117 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Amat, Matrix.of_apply, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hBB : ∑ e', ((∑ x, B x e * B x e' : ℕ) : ℚ) = 36 := by
    have : ∑ e', ∑ x, B x e * B x e' = 36 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul, hcol]
      norm_num
    exact_mod_cast this
  rw [hBB]
  simp [hE]
  norm_num

omit [Fintype P0] [DecidableEq L0] [Fintype E] [DecidableEq E] in
lemma col_sum (B : X → E → ℕ) (hle : ∀ x e, B x e ≤ 2) (e : E)
    (hc : (univ.filter fun x => B x e = 2).card = 2 ∧ (univ.filter fun x => B x e = 1).card = 2) :
    ∑ x, B x e = 6 := by
  have p1 : ∀ x, B x e = (if B x e = 1 then 1 else 0) + 2 * (if B x e = 2 then 1 else 0) := by
    intro x; have := hle x e; generalize B x e = b at *; interval_cases b <;> simp
  rw [Finset.sum_congr rfl (fun x _ => p1 x), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_filter, ← Finset.card_filter, hc.1, hc.2]
  norm_num

/-- Proposition `o5crit` (b): for `B` with (F3), words `f'` with (F1) whose classes have the
values `1_Sᵀ A⁻¹ 1_S = 9/13` and `1_Sᵀ A⁻¹ 1_T = 1/39` (different coordinates) satisfy (F2)
with `B` (nonsingularity of `A = 18 I + 5 J - BᵀB` as hypothesis). -/
theorem crit_b (B : X → E → ℕ)
    (F3_row : ∀ x, (∀ e, B x e ≤ 2) ∧ (univ.filter fun e => B x e = 2).card = 2 ∧
      (univ.filter fun e => B x e = 1).card = 2)
    (F3_col : ∀ e, (univ.filter fun x => B x e = 2).card = 2 ∧
      (univ.filter fun x => B x e = 1).card = 2)
    (hL : Fintype.card L0 = 13) (hE : Fintype.card E = 27) (hA : IsUnit (Amat B).det)
    (f : E → L0 → Fin 3) (F1 : ∀ L y, (univ.filter fun e => f e L = y).card = 9)
    (hdiag : ∀ L s, ind f L s ⬝ᵥ ((Amat B)⁻¹ *ᵥ ind f L s) = 9 / 13)
    (hoff : ∀ L L' s s', L ≠ L' → ind f L s ⬝ᵥ ((Amat B)⁻¹ *ᵥ ind f L' s') = 1 / 39) :
    ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5 := by
  classical
  have hle : ∀ x e, B x e ≤ 2 := fun x => (F3_row x).1
  have hrow : ∀ x, ∑ e, B x e = 6 := by
    intro x
    have h := col_sum (X := E) (E := X) (fun e x => B x e) (fun e x => hle x e) x
      ⟨(F3_row x).2.1, (F3_row x).2.2⟩
    exact h
  have hcol : ∀ e, ∑ x, B x e = 6 := fun e => col_sum B hle e (F3_col e)
  have hAs : (Amat B)ᵀ = Amat B := by
    ext e e'
    simp only [Amat, Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := e'), mul_comm]
  have hG := Crit.crit_b (Amat B) hAs hA (Amat_mulVec_one B hE hrow hcol) hL hE f F1 hdiag hoff
  intro e e' hne
  have h := congrFun (congrFun hG e) e'
  rw [gram_apply] at h
  simp only [Amat, Matrix.of_apply, hne, ite_false, zero_add] at h
  have : ((agree f e e' + ∑ x, B x e * B x e' : ℕ) : ℚ) = 5 := by
    push_cast; rw [h]; push_cast; ring
  exact_mod_cast this

end O5Data

end Order5
end Plane18
