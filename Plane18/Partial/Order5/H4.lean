import Plane18.Partial.Order5.Crit

/-!
# Order-5 collineations: Lemma `o5H4` (`det A = 3^12 · 13 · i²`)

Paper `plane18-collineation-groups/paper/main.tex`, Lemma `o5H4`.

`Y` is the `E × (L0 × Fin 3)` incidence matrix of the words and the coordinate values
(`Crit.Y`), `|L0| = 13`, `|E| = 27`. The statement: `det (Y Yᵀ) = 3^12 · 13 · i²` for an integer `i`.
No other hypothesis on the words is needed; with (F2) and the diagonal value of (F3),
`Y Yᵀ = A = 18 I + 5 J - BᵀB` (`O5Data.gram_eq`), which gives the lemma as stated in the paper
(`O5Data.det_Amat`, including the singular case with `i = 0`).

The paper's proof uses `det M = det M^⊥` for a primitive sublattice `M` of the unimodular lattice
`ℤ^39`. Here the lattice argument is replaced by two determinant identities for the integer matrix
`Z` whose rows are the `27` rows of `Y` and the basis `k_L = u_L - u_{L₀}` (`L ≠ L₀`) of `K ∩ ℤ^39`
(`u_L` the indicator of the block of `L`), with Gram matrix `G = 3 (I + J)_12`:

* `Z Zᵀ = diag(Y Yᵀ, G)` (rows of `Y` are orthogonal to `K`), so `(det Z)² = det (Y Yᵀ) · det G`;
* `det G ∣ det Z`: `T` is the unimodular matrix that replaces the standard basis vector `e_{(L,0)}`
  (`L ≠ L₀`) by `k_L` (`T = 1 + N`, `N² = 0`); `Z T` is block lower triangular with diagonal blocks
  `X` and `G`, so `det Z · det T = det X · det G`.

With `det G = 3^12 · 13 ≠ 0` this gives `det (Y Yᵀ) = det G · (det X · det T)²`.
This is exactly the index computation `[ℤ^39 : M ⊕ M^⊥] = det M^⊥` of the paper in matrix form.
-/

open Finset Matrix

namespace Plane18
namespace Order5
namespace H4

variable {E L0 : Type*} [Fintype E] [Fintype L0] [DecidableEq E] [DecidableEq L0]

/-- The integer version of `Crit.Y`. -/
def YZ (f : E → L0 → Fin 3) : Matrix E (L0 × Fin 3) ℤ :=
  Matrix.of fun e p => if f e p.1 = p.2 then 1 else 0

/-- `PK L₀ q`: `q = (L, 0)` with `L ≠ L₀`, the positions of the basis of `K`. -/
def PK (L₀ : L0) (q : L0 × Fin 3) : Prop := q.2 = 0 ∧ q.1 ≠ L₀

instance (L₀ : L0) : DecidablePred (PK L₀) := fun q => by unfold PK; infer_instance

/-- The basis `u_L - u_{L₀}` (`L ≠ L₀`) of `K ∩ ℤ^39`, indexed by `(L, 0)`. -/
def Kb (L₀ : L0) : Matrix {q // PK L₀ q} (L0 × Fin 3) ℤ :=
  Matrix.of fun j q => (if q.1 = j.1.1 then 1 else 0) - (if q.1 = L₀ then 1 else 0)

omit [Fintype E] [DecidableEq E] [DecidableEq L0] in
lemma sum_YZ (f : E → L0 → Fin 3) (e : E) (g : L0 × Fin 3 → ℤ) :
    ∑ q, YZ f e q * g q = ∑ L, g (L, f e L) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun L _ => ?_
  simp [YZ, ite_mul]

omit [Fintype E] [DecidableEq E] in
lemma YZ_mul_Kb (f : E → L0 → Fin 3) (L₀ : L0) : YZ f * (Kb L₀)ᵀ = 0 := by
  ext e j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [sum_YZ]
  simp [Kb, Finset.sum_sub_distrib]

omit [Fintype L0] [DecidableEq L0] in
lemma P0_eq_iff {L₀ : L0} (j l : {q // PK L₀ q}) : j.1.1 = l.1.1 ↔ j = l := by
  constructor
  · intro h
    apply Subtype.ext
    exact Prod.ext h (j.2.1.trans l.2.1.symm)
  · rintro rfl; rfl

omit [DecidableEq L0] in
lemma sum_fst (g : L0 → ℤ) : ∑ q : L0 × Fin 3, g q.1 = 3 * ∑ L, g L := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_mul, mul_comm]

/-- `G = Kb Kbᵀ = 3 (I + J)`. -/
lemma Kb_mul_Kb (L₀ : L0) :
    Kb L₀ * (Kb L₀)ᵀ = Matrix.of fun j l => 3 * ((if j = l then 1 else 0) + 1) := by
  ext j l
  have hs := sum_fst (fun L : L0 => ((if L = j.1.1 then (1 : ℤ) else 0) - if L = L₀ then 1 else 0) *
    ((if L = l.1.1 then 1 else 0) - if L = L₀ then 1 else 0))
  rw [Matrix.mul_apply]
  simp only [Kb, Matrix.transpose_apply, Matrix.of_apply]
  rw [hs]
  congr 1
  have hj := j.2.2
  have hl := l.2.2
  simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_neg hj, if_neg hl]
  by_cases h : j = l
  · subst h; simp [Ne.symm hj]
  · have h' : j.1.1 ≠ l.1.1 := fun e => h ((P0_eq_iff j l).1 e)
    simp [h, h', Ne.symm hl]

lemma card_I0 (L₀ : L0) (hL : Fintype.card L0 = 13) : Fintype.card {q // PK L₀ q} = 12 := by
  have e : {q // PK L₀ q} ≃ {L : L0 // ¬ L = L₀} :=
    { toFun := fun q => ⟨q.1.1, q.2.2⟩
      invFun := fun L => ⟨(L.1, 0), rfl, L.2⟩
      left_inv := fun q => by
        apply Subtype.ext; exact Prod.ext rfl q.2.1.symm
      right_inv := fun L => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hL]

lemma card_I1 (L₀ : L0) (hL : Fintype.card L0 = 13) :
    Fintype.card {q // ¬ PK L₀ q} = 27 := by
  rw [Fintype.card_subtype_compl, card_I0 L₀ hL, Fintype.card_prod, hL, Fintype.card_fin]

/-- `det G = 3^12 · 13`. -/
lemma det_G (L₀ : L0) (hL : Fintype.card L0 = 13) :
    (Kb L₀ * (Kb L₀)ᵀ).det = 3 ^ 12 * 13 := by
  rw [Kb_mul_Kb]
  have : (Matrix.of fun j l : {q // PK L₀ q} => (3 : ℤ) * ((if j = l then 1 else 0) + 1)) =
      (3 : ℤ) • (1 + replicateCol Unit (fun _ : {q // PK L₀ q} => (1 : ℤ)) *
        replicateRow Unit (fun _ : {q // PK L₀ q} => (1 : ℤ))) := by
    ext j l
    simp [Matrix.one_apply, Matrix.mul_apply]
  rw [this, Matrix.det_smul, det_one_add_replicateCol_mul_replicateRow, card_I0 L₀ hL]
  simp [dotProduct, card_I0 L₀ hL]

/-- The unimodular matrix replacing `e_{(L,0)}` (`L ≠ L₀`) by `u_L - u_{L₀}`. -/
def T (L₀ : L0) : Matrix (L0 × Fin 3) (L0 × Fin 3) ℤ :=
  Matrix.of fun r q => if PK L₀ q then (if r.1 = q.1 then 1 else 0) - (if r.1 = L₀ then 1 else 0)
    else (if r = q then 1 else 0)

omit [Fintype L0] in
lemma T_col (L₀ : L0) (r : L0 × Fin 3) (j : {q // PK L₀ q}) : T L₀ r j.1 = Kb L₀ j r := by
  simp [T, Kb, j.2]

lemma T_sq (L₀ : L0) : (T L₀ - 1) * (T L₀ - 1) = 0 := by
  ext r q
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [T, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  by_cases hs : PK L₀ s
  · have hz : ∀ q, PK L₀ q → ((if s.1 = q.1 then (1 : ℤ) else 0) - (if s.1 = L₀ then 1 else 0)) -
        (if s = q then 1 else 0) = 0 := by
      intro q hq
      have e1 : s.1 = q.1 ↔ s = q := by
        constructor
        · intro h; exact Prod.ext h (hs.1.trans hq.1.symm)
        · rintro rfl; rfl
      by_cases h : s = q
      · simp [h, hq.2]
      · simp [h, hs.2, mt e1.1 h]
    by_cases hq : PK L₀ q
    · rw [if_pos hq, hz q hq, mul_zero]
    · rw [if_neg hq]; simp
  · rw [if_neg hs]; simp

lemma isUnit_det_T (L₀ : L0) : IsUnit (T L₀).det := by
  have h : T L₀ * (2 - T L₀) = 1 := by
    have := T_sq L₀
    have e : (2 : Matrix (L0 × Fin 3) (L0 × Fin 3) ℤ) - T L₀ = 1 - (T L₀ - 1) := by
      rw [show (2 : Matrix (L0 × Fin 3) (L0 × Fin 3) ℤ) = 1 + 1 from one_add_one_eq_two.symm]
      abel
    rw [e]
    calc T L₀ * (1 - (T L₀ - 1)) = (1 + (T L₀ - 1)) * (1 - (T L₀ - 1)) := by
          rw [add_sub_cancel]
      _ = 1 - (T L₀ - 1) * (T L₀ - 1) := by noncomm_ring
      _ = 1 := by rw [this, sub_zero]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact IsUnit.of_mul_eq_one _ hd

/-- Lemma `o5H4`, integer form: `det (Y Yᵀ) = 3^12 · 13 · i²`. -/
theorem det_YZ (f : E → L0 → Fin 3) (hL : Fintype.card L0 = 13) (hE : Fintype.card E = 27) :
    ∃ i : ℤ, (YZ f * (YZ f)ᵀ).det = 3 ^ 12 * 13 * i ^ 2 := by
  have hne : Nonempty L0 := Fintype.card_pos_iff.mp (by rw [hL]; norm_num)
  obtain ⟨L₀⟩ := hne
  set I0 := {q // PK L₀ q}
  set I1 := {q // ¬ PK L₀ q}
  have eE : I1 ≃ E := Fintype.equivOfCardEq (by rw [card_I1 L₀ hL, hE])
  let σ : I1 ⊕ I0 ≃ L0 × Fin 3 := (Equiv.sumComm _ _).trans (Equiv.sumCompl (PK L₀))
  let Y' : Matrix I1 (L0 × Fin 3) ℤ := (YZ f).submatrix eE id
  let F : Matrix (I1 ⊕ I0) (L0 × Fin 3) ℤ := fromRows Y' (Kb L₀)
  let Z : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℤ := F.submatrix id σ
  have hY'K : Y' * (Kb L₀)ᵀ = 0 := by
    have := YZ_mul_Kb f L₀
    ext i j
    have h := congrFun (congrFun this (eE i)) j
    simpa [Y', Matrix.mul_apply] using h
  have hY'Y' : (Y' * Y'ᵀ).det = (YZ f * (YZ f)ᵀ).det := by
    have : Y' * Y'ᵀ = (YZ f * (YZ f)ᵀ).submatrix eE eE := by
      rw [← Matrix.submatrix_mul_equiv (YZ f) (YZ f)ᵀ eE (Equiv.refl _) eE]
      rfl
    rw [this, Matrix.det_submatrix_equiv_self]
  -- `Z Zᵀ = diag (Y' Y'ᵀ, G)`
  have hZZ : Z * Zᵀ = fromBlocks (Y' * Y'ᵀ) 0 0 (Kb L₀ * (Kb L₀)ᵀ) := by
    have : Z * Zᵀ = F * Fᵀ := by
      show F.submatrix id σ * (F.submatrix id σ)ᵀ = F * Fᵀ
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv F Fᵀ id σ id]
      rfl
    rw [this, transpose_fromRows, fromRows_mul_fromCols, hY'K]
    congr
    rw [← Matrix.transpose_transpose (Kb L₀ * Y'ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      hY'K, Matrix.transpose_zero]
  have hdZ : Z.det ^ 2 = (YZ f * (YZ f)ᵀ).det * (3 ^ 12 * 13) := by
    have := congrArg Matrix.det hZZ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁, hY'Y', det_G L₀ hL]
      at this
    rw [sq, this]
  -- `Z T` is block lower triangular
  let M : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℤ := (F * T L₀).submatrix id σ
  have hZT : Z * (T L₀).submatrix σ σ = M := Matrix.submatrix_mul_equiv F (T L₀) id σ σ
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    have h := congrFun (congrFun hY'K i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    simp only [M, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.mul_apply,
      F, fromRows_apply_inl, Matrix.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show σ (Sum.inr j) = j.1 from rfl, T_col]
  have h22 : M.toBlocks₂₂ = Kb L₀ * (Kb L₀)ᵀ := by
    ext i j
    simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.mul_apply,
      F, fromRows_apply_inr, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show σ (Sum.inr j) = j.1 from rfl, T_col]
  have hdM : M.det = M.toBlocks₁₁.det * (3 ^ 12 * 13) := by
    rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, h22, det_G L₀ hL]
    simp only [Matrix.toBlocks_fromBlocks₁₁]
  have hT : IsUnit ((T L₀).submatrix σ σ).det := by
    rw [Matrix.det_submatrix_equiv_self]; exact isUnit_det_T L₀
  obtain ⟨u, hu⟩ := hT
  have hdZT : Z.det * (u : ℤ) = M.toBlocks₁₁.det * (3 ^ 12 * 13) := by
    rw [hu, ← Matrix.det_mul, hZT, hdM]
  have hu2 : (u : ℤ) * u = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  set x := M.toBlocks₁₁.det
  have hz : Z.det = 3 ^ 12 * 13 * (x * u) := by
    calc Z.det = Z.det * (u * u) := by rw [hu2, mul_one]
      _ = (Z.det * u) * u := by ring
      _ = _ := by rw [hdZT]; ring
  refine ⟨x * u, ?_⟩
  have h3 : (3 : ℤ) ^ 12 * 13 ≠ 0 := by norm_num
  apply mul_right_cancel₀ h3
  rw [← hdZ, hz]
  ring

lemma gram_cast (f : E → L0 → Fin 3) :
    Crit.Y f * (Crit.Y f)ᵀ = (Int.castRingHom ℚ).mapMatrix (YZ f * (YZ f)ᵀ) := by
  ext e e'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Crit.Y, YZ, Matrix.of_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- Lemma `o5H4` for the words alone: `det (Y Yᵀ) = 3^12 · 13 · i²` (`|L0| = 13`, `|E| = 27`). -/
theorem det_Y (f : E → L0 → Fin 3) (hL : Fintype.card L0 = 13) (hE : Fintype.card E = 27) :
    ∃ i : ℤ, (Crit.Y f * (Crit.Y f)ᵀ).det = 3 ^ 12 * 13 * (i : ℚ) ^ 2 := by
  obtain ⟨i, hi⟩ := det_YZ f hL hE
  refine ⟨i, ?_⟩
  rw [gram_cast, ← RingHom.map_det, hi, eq_intCast]
  push_cast; ring

end H4

namespace O5Data

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq L0] [DecidableEq E]

/-- Lemma `o5H4`: if words with (F1)–(F3) exist for `B` (here: `O5Data`, which contains (F1),
(F2) and the diagonal value of (F3)), then `det A = 3^12 · 13 · i²` for an integer `i`, where
`A = 18 I + 5 J - BᵀB`. No nonsingularity hypothesis (`i = 0` if `A` is singular). -/
theorem det_Amat (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) :
    ∃ i : ℤ, (Amat D.B).det = 3 ^ 12 * 13 * (i : ℚ) ^ 2 := by
  rw [← D.gram_eq hL]
  exact H4.det_Y D.f hL D.card_E

end O5Data

end Order5
end Plane18
