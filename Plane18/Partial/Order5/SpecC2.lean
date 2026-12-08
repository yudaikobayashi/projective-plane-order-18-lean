import Plane18.Partial.Order5.Spec

/-!
# Order-5 collineations: `c₂(ℰ) ≤ 195` (Proposition `o5spec`)

Paper `plane18-collineation-groups/paper/main.tex`, Proposition `o5spec`, first statement:
`c₂(ℰ) = Σ_{ℰ' ≠ ℰ} C(a(ℰ,ℰ'), 2) ≤ 195` for every word.

The paper: `Q = Π₁ A Π₁` (`A = Y Yᵀ`, `Π₁ = I - J/27`) is positive semidefinite and
`Q = 18 Π₁ - Π₁ BᵀB Π₁ ⪯ 18 I`, so `Q² ⪯ 18 Q`; the diagonal entry gives `c₂ ≤ 195`.

Here no spectral theory is used. With `M = Π₁ BᵀB Π₁ = (B Π₁)ᵀ (B Π₁)` and `Q = (Π₁ Y)(Π₁ Y)ᵀ`
one has `Q + M = 18 Π₁` (from `A + BᵀB = 18 I + 5 J`), so `Q` and `M` commute and
`18 Q - Q² = Q M`. Then
`18 · Q M = Q M (Q + M) = Q M Q + M Q M = (B Π₁ Q)ᵀ(B Π₁ Q) + (Yᵀ Π₁ M)ᵀ(Yᵀ Π₁ M)`,
whose diagonal is a sum of squares. So `(Q²)_{ℰℰ} ≤ 18 Q_{ℰℰ}` (`SpecC2.diag_sq_le`).
The entries `Q_{ℰℰ'} = a(ℰ,ℰ') - 13/3` come from the row sums `117` of `A` ((F1)).

* `SpecC2.diag_sq_le`: the matrix core (`Q + M = c Π`, `Π` acting as identity on `Q`, `M`,
  `Q = Z Zᵀ`, `M = Cᵀ C` ⇒ `(Q Q)_{ii} ≤ c Q_{ii}`).
* `O5Data.sum_sq_agree_le`: `Σ_{ℰ'} (a(ℰ,ℰ') - 13/3)² ≤ 156`.
* `O5Data.c2_le`: `c₂(ℰ) ≤ 195`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5
namespace SpecC2

variable {n : Type*} [Fintype n]

lemma diag_transpose_mul_self_nonneg {m : Type*} [Fintype m] (Z : Matrix m n ℚ) (i : n) :
    0 ≤ (Zᵀ * Z) i i := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg _

/-- The matrix core of `Q² ⪯ c Q`, diagonal entries only. -/
theorem diag_sq_le (Pi Q M : Matrix n n ℚ) (c : ℚ) (hc : 0 < c)
    (hsum : Q + M = c • Pi) (hQP : Q * Pi = Q) (hPQ : Pi * Q = Q) (hMP : M * Pi = M)
    {m1 m2 : Type*} [Fintype m1] [Fintype m2] (Z : Matrix n m1 ℚ) (C : Matrix m2 n ℚ)
    (hQ : Q = Z * Zᵀ) (hM : M = Cᵀ * C) (i : n) :
    (Q * Q) i i ≤ c * Q i i := by
  have hQt : Qᵀ = Q := by rw [hQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMt : Mᵀ = M := by rw [hM, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM' : M = c • Pi - Q := by rw [← hsum]; abel
  have hQM : Q * M = c • Q - Q * Q := by
    rw [hM', Matrix.mul_sub, Matrix.mul_smul, hQP]
  have hMQ : M * Q = c • Q - Q * Q := by
    rw [hM', Matrix.sub_mul, Matrix.smul_mul, hPQ]
  have hcomm : Q * M = M * Q := by rw [hQM, hMQ]
  have key : c • (Q * M) = (C * Q)ᵀ * (C * Q) + (Zᵀ * M)ᵀ * (Zᵀ * M) := by
    have h1 : c • (Q * M) = Q * M * (Q + M) := by
      rw [hsum, Matrix.mul_smul, Matrix.mul_assoc, hMP]
    have h2 : (C * Q)ᵀ * (C * Q) = Q * M * Q := by
      rw [Matrix.transpose_mul, hQt, hM]; simp only [Matrix.mul_assoc]
    have h3 : (Zᵀ * M)ᵀ * (Zᵀ * M) = M * Q * M := by
      rw [Matrix.transpose_mul, hMt, Matrix.transpose_transpose, hQ]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, Matrix.mul_add, Matrix.mul_assoc Q M M, ← Matrix.mul_assoc Q M M, hcomm]
  have hnn : 0 ≤ c * (Q * M) i i := by
    have := congrArg (fun N : Matrix n n ℚ => N i i) key
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at this
    rw [this]
    exact add_nonneg (diag_transpose_mul_self_nonneg _ i) (diag_transpose_mul_self_nonneg _ i)
  have hQMi : 0 ≤ (Q * M) i i := nonneg_of_mul_nonneg_right (by linarith) hc
  rw [hQM] at hQMi
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hQMi
  linarith

end SpecC2

namespace O5Data

open Crit SpecC2

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq E] [DecidableEq L0]

/-- Row sums of the agreement matrix: `Σ_{ℰ'} a(ℰ,ℰ') = 117` (by (F1), `|L0| = 13`). -/
lemma sum_agree_row (D : O5Data P0 L0 E X) (e : E) : ∑ e', agree D.f e e' = 117 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  simp only [agree, card_filter]
  rw [Finset.sum_comm]
  have : ∀ L, (∑ e', if D.f e L = D.f e' L then 1 else 0) = 9 := by
    intro L
    rw [← card_filter, ← D.F1 L (D.f e L)]
    congr 1; ext e'; simp [eq_comm]
  rw [Finset.sum_congr rfl fun L _ => this L, sum_const, card_univ, hL, smul_eq_mul]

lemma agree_comm {E L0 : Type*} [Fintype L0] (f : E → L0 → Fin 3) (e e' : E) :
    agree f e e' = agree f e' e := by
  simp only [agree]; congr 1; ext L; simp [eq_comm]

/-- `Σ_{ℰ'} (a(ℰ,ℰ') - 13/3)² ≤ 18 · 26/3 = 156`, the diagonal of `Q² ⪯ 18 Q`. -/
theorem sum_sq_agree_le (D : O5Data P0 L0 E X) (e : E) :
    ∑ e', ((agree D.f e e' : ℚ) - 13 / 3) ^ 2 ≤ 156 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  have hE : Fintype.card E = 27 := D.card_E
  let Jm : Matrix E E ℚ := Matrix.of fun _ _ => 1
  let Pi : Matrix E E ℚ := 1 - (1 / 27 : ℚ) • Jm
  let Bq : Matrix X E ℚ := Matrix.of fun x e => (D.B x e : ℚ)
  let A : Matrix E E ℚ := Y D.f * (Y D.f)ᵀ
  let G : Matrix E E ℚ := Bqᵀ * Bq
  have hA : ∀ e e', A e e' = (agree D.f e e' : ℚ) := fun e e' => gram_apply D.f e e'
  have hAG : A + G = (18 : ℚ) • (1 : Matrix E E ℚ) + (5 : ℚ) • Jm := by
    have hgram := D.gram_eq hL
    ext i j
    simp only [A, G, hgram, Amat, Bq, Jm, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    push_cast
    split_ifs <;> ring
  have hJJ : Jm * Jm = (27 : ℚ) • Jm := by
    ext i j; simp [Jm, Matrix.mul_apply, hE]
  have hPt : Piᵀ = Pi := by
    ext i j
    simp only [Pi, Jm, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, eq_comm]
  have hPJ : Pi * Jm = 0 := by
    simp only [Pi, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJJ, smul_smul]; norm_num
  have hJP : Jm * Pi = 0 := by
    simp only [Pi, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hJJ, smul_smul]; norm_num
  have hPP : Pi * Pi = Pi := by
    conv_lhs => rw [show Pi = 1 - (1 / 27 : ℚ) • Jm from rfl]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_zero, sub_zero]
  have hAJ : A * Jm = (117 : ℚ) • Jm := by
    ext i j
    simp only [Matrix.mul_apply, hA, Jm, Matrix.of_apply, mul_one, Matrix.smul_apply,
      smul_eq_mul]
    exact_mod_cast D.sum_agree_row i
  have hJA : Jm * A = (117 : ℚ) • Jm := by
    ext i j
    simp only [Matrix.mul_apply, hA, Jm, Matrix.of_apply, one_mul, Matrix.smul_apply,
      smul_eq_mul]
    simp_rw [agree_comm D.f _ j]
    exact_mod_cast D.sum_agree_row j
  let Q : Matrix E E ℚ := Pi * A * Pi
  let M : Matrix E E ℚ := Pi * G * Pi
  have hQform : Q = A - (13 / 3 : ℚ) • Jm := by
    have h1 : Pi * A = A - (13 / 3 : ℚ) • Jm := by
      simp only [Pi, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJA, smul_smul]; norm_num
    simp only [Q, h1, Matrix.sub_mul, Matrix.smul_mul, hJP, smul_zero, sub_zero]
    simp only [Pi, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hAJ, smul_smul]; norm_num
  have hsum : Q + M = (18 : ℚ) • Pi := by
    simp only [Q, M]
    rw [← Matrix.add_mul, ← Matrix.mul_add, hAG, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, hPJ, smul_zero, add_zero, Matrix.smul_mul, hPP]
  have hQP : Q * Pi = Q := by simp only [Q, Matrix.mul_assoc, hPP]
  have hPQ : Pi * Q = Q := by simp only [Q, ← Matrix.mul_assoc, hPP]
  have hMP : M * Pi = M := by simp only [M, Matrix.mul_assoc, hPP]
  have hQZ : Q = (Pi * Y D.f) * (Pi * Y D.f)ᵀ := by
    simp only [Q, A, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
  have hMC : M = (Bq * Pi)ᵀ * (Bq * Pi) := by
    simp only [M, G, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
  have hdiag := diag_sq_le Pi Q M 18 (by norm_num) hsum hQP hPQ hMP _ _ hQZ hMC e
  have hQe : ∀ i j, Q i j = (agree D.f i j : ℚ) - 13 / 3 := by
    intro i j
    rw [hQform]; simp [hA, Jm]
  have hl : (Q * Q) e e = ∑ e', ((agree D.f e e' : ℚ) - 13 / 3) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hQe, hQe, agree_comm D.f e' e, sq]
  have hd : agree D.f e e = 13 := by simp [agree, hL]
  rw [hl, hQe, hd] at hdiag
  linarith

/-- Proposition `o5spec`: `c₂(ℰ) = Σ_{ℰ' ≠ ℰ} C(a(ℰ,ℰ'), 2) ≤ 195`. -/
theorem c2_le (D : O5Data P0 L0 E X) (e : E) :
    ∑ e' ∈ univ.erase e, (agree D.f e e').choose 2 ≤ 195 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  have hE : Fintype.card E = 27 := D.card_E
  have hd : agree D.f e e = 13 := by simp [agree, hL]
  have h1 := D.sum_sq_agree_le e
  have hs : ∑ e', (agree D.f e e' : ℚ) = 117 := by exact_mod_cast D.sum_agree_row e
  have hexp : ∑ e', ((agree D.f e e' : ℚ) - 13 / 3) ^ 2 =
      ∑ e', (agree D.f e e' : ℚ) ^ 2 - 26 / 3 * ∑ e', (agree D.f e e' : ℚ) + 27 * (169 / 9) := by
    have : ∀ e', ((agree D.f e e' : ℚ) - 13 / 3) ^ 2 =
        (agree D.f e e' : ℚ) ^ 2 - 26 / 3 * (agree D.f e e' : ℚ) + 169 / 9 := fun _ => by ring
    rw [Finset.sum_congr rfl fun e' _ => this e', sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, hE]
    norm_num
  rw [hexp, hs] at h1
  have hq : ((∑ e' ∈ univ.erase e, (agree D.f e e').choose 2 : ℕ) : ℚ) ≤ 195 := by
    push_cast
    simp_rw [Nat.cast_choose_two]
    have hsq := Finset.add_sum_erase univ (fun e' => (agree D.f e e' : ℚ) ^ 2) (mem_univ e)
    have hsl := Finset.add_sum_erase univ (fun e' => (agree D.f e e' : ℚ)) (mem_univ e)
    simp only [hd] at hsq hsl
    have : ∑ e' ∈ univ.erase e, (agree D.f e e' : ℚ) * ((agree D.f e e' : ℚ) - 1) / 2 =
        (∑ e' ∈ univ.erase e, (agree D.f e e' : ℚ) ^ 2 -
          ∑ e' ∈ univ.erase e, (agree D.f e e' : ℚ)) / 2 := by
      rw [← sum_sub_distrib, sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    push_cast at hsq hsl
    linarith
  exact_mod_cast hq

end O5Data

end Order5
end Plane18
