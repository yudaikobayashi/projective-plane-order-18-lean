import Plane18.Partial.Order5.Sym
import Plane18.Partial.Order5.Crit

/-!
# Order-5 collineations: `disc N` in the coisotropic case, and the dual side of `o5sym`

Paper `plane18-collineation-groups/paper/main.tex`, Lemma `o5cois` (last statement) and
Theorem `o5sym` (the remark "Dually, for `BBᵀ` it is on the columns").

* `Sym.disc_of_cois` (Lemma `o5cois`, coisotropic case): if `|X| = 27` and `W = B(1^⊥)` is
  coisotropic, then `27 = r + 2 dim W^⊥` and the Gram determinant of any basis of `1^⊥` modulo the
  radical of `G|_{1^⊥}` is `(-1)^((27 - r)/2)`, i.e. `disc N = (-1)^((27-r)/2)`.
* `Sym.o5sym_nine_disc`, `Sym.o5sym_one_disc`: Theorem `o5sym` with its conclusion
  `disc N = (-1)^((27-r)/2)`.
* For `O5Data`: `card_X` (`|X| = 27` from (F3)), `diag_row` (`(BBᵀ)_{xx} = 10`), `F2_dual`
  (the dual (F2) for the words `g`, from (T5)), `card_P0` (`|P0| = 13`).
* `O5Data.o5sym_nine`, `O5Data.o5sym_one` (rows, `W = B(1^⊥)`, form `BᵀB`) and
  `O5Data.o5sym_nine_dual`, `O5Data.o5sym_one_dual` (columns: an automorphism `(σ, ρ)` whose
  column permutation `ρ` has `ρ^9 = 1` and at most three orbits, resp. `ρ^27 = 1` and one orbit;
  then `Bᵀ(1^⊥)` is coisotropic, with `disc = (-1)^((27-r')/2)` for the rank `r'` of the form
  `BBᵀ` on `1^⊥ ⊆ 𝔽₃^X`, and `r' ≠ 13`). The dual statements are the row statements applied to
  `Bᵀ` and the words `g` (hypotheses (T5) and the row values of (F3)).
-/

open Finset Module

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5
namespace Sym

open Cois Mod3

variable {X E L0 : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype L0]

/-- Lemma `o5cois`, last statement: if `|X| = 27` and `W` is coisotropic, then
`27 = r + 2 dim W^⊥` and `disc N = (-1)^((27 - r)/2)` (Gram determinant of any basis of `1^⊥`
modulo the radical). -/
theorem disc_of_cois (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (hco : dot3.orthogonal (Wsp B) ≤ Wsp B)
    {m : ℕ} (x : Fin m → onePerp E)
    (hspan : Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form B) = ⊤)
    (hind : ∀ c : Fin m → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (form B) → c = 0) :
    27 = m + 2 * finrank (ZMod 3) (dot3.orthogonal (Wsp B)) ∧
      (Mod3.gram (form B) x).det = (-1) ^ ((27 - m) / 2) := by
  obtain ⟨h1, h2, h3⟩ := transfer f B hL hF2 hdiag x hspan hind
  have hinf : Wsp B ⊓ dot3.orthogonal (Wsp B) = dot3.orthogonal (Wsp B) := inf_eq_right.mpr hco
  rw [hinf] at h1
  obtain ⟨hc, hsq⟩ := hyperbolic (Wsp B) hco (psi B ∘ x) (fun i => psi_mem B (x i)) h1 h2
  rw [h3] at hsq
  have hne := det_gram_ne_zero (form B) (form_symm f B hL hF2 hdiag) x hspan hind
  set k := finrank (ZMod 3) (dot3.orthogonal (Wsp B))
  have hk : (27 - m) / 2 = k := by omega
  refine ⟨by omega, ?_⟩
  rw [hk]
  have hpm : ((-1 : ZMod 3) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have h1' := eq_one_of_isSquare_ne_zero hsq (mul_ne_zero (pow_ne_zero _ (by decide)) hne)
  calc (Mod3.gram (form B) x).det = ((-1) ^ k * (-1) ^ k) * (Mod3.gram (form B) x).det := by
        rw [hpm, one_mul]
    _ = (-1) ^ k * ((-1) ^ k * (Mod3.gram (form B) x).det) := by ring
    _ = (-1) ^ k := by rw [h1', mul_one]

/-- Theorem `o5sym`, first case, with `disc N = (-1)^((27-r)/2)`. -/
theorem o5sym_nine_disc (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (σ : Equiv.Perm X) (ρ : Equiv.Perm E)
    (hB : ∀ x e, B (σ x) (ρ e) = B x e) (s : Fin 3 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h9 : σ ^ 9 = 1)
    (hodd : Odd (formRank (form B))) (hgt : 9 < formRank (form B)) :
    dot3.orthogonal (Wsp B) ≤ Wsp B ∧
      ∀ x : Fin (formRank (form B)) → onePerp E,
        Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form B) = ⊤ →
        (∀ c : Fin (formRank (form B)) → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (form B) →
          c = 0) →
        (Mod3.gram (form B) x).det = (-1) ^ ((27 - formRank (form B)) / 2) := by
  have hco := o5sym_nine f B hL hF2 hdiag σ ρ hB s hcyc h9 hodd hgt
  exact ⟨hco, fun x hspan hind => (disc_of_cois f B hL hX hF2 hdiag hco x hspan hind).2⟩

/-- Theorem `o5sym`, second case, with `disc N = (-1)^((27-r)/2)`. -/
theorem o5sym_one_disc (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (σ : Equiv.Perm X) (ρ : Equiv.Perm E)
    (hB : ∀ x e, B (σ x) (ρ e) = B x e) (s : Fin 1 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h27 : σ ^ 27 = 1)
    (hodd : Odd (formRank (form B))) :
    dot3.orthogonal (Wsp B) ≤ Wsp B ∧
      ∀ x : Fin (formRank (form B)) → onePerp E,
        Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form B) = ⊤ →
        (∀ c : Fin (formRank (form B)) → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (form B) →
          c = 0) →
        (Mod3.gram (form B) x).det = (-1) ^ ((27 - formRank (form B)) / 2) := by
  have hco := o5sym_one f B hL hF2 hdiag σ ρ hB s hcyc h27 hodd
  exact ⟨hco, fun x hspan hind => (disc_of_cois f B hL hX hF2 hdiag hco x hspan hind).2⟩

end Sym

/-! ### For `O5Data`: rows and columns -/

namespace O5Data

open Sym Cois Mod3

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq E] [DecidableEq X]

/-- `|X| = 27`: by (F3) all row and column sums of `B` are `6`. -/
theorem card_X (D : O5Data P0 L0 E X) : Fintype.card X = 27 := by
  have hle : ∀ x e, D.B x e ≤ 2 := fun x => (D.F3_row x).1
  have hrow : ∀ x, ∑ e, D.B x e = 6 := fun x =>
    col_sum (X := E) (E := X) (fun e x => D.B x e) (fun e x => hle x e) x
      ⟨(D.F3_row x).2.1, (D.F3_row x).2.2⟩
  have hcol : ∀ e, ∑ x, D.B x e = 6 := fun e => col_sum D.B hle e (D.F3_col e)
  have h := Finset.sum_comm (s := (univ : Finset X)) (t := (univ : Finset E)) (f := fun x e => D.B x e)
  simp only [hrow, hcol, Finset.sum_const, Finset.card_univ, smul_eq_mul, D.card_E] at h
  omega

open Classical in
/-- The diagonal value `(BBᵀ)_{xx} = 10` from (F3) (rows). -/
theorem diag_row (D : O5Data P0 L0 E X) (x : X) : ∑ e, D.B x e * D.B x e = 10 := by
  have hrow := D.F3_row x
  have : ∀ e, D.B x e * D.B x e =
      4 * (if D.B x e = 2 then 1 else 0) + (if D.B x e = 1 then 1 else 0) := by
    intro e
    have := hrow.1 e
    interval_cases h : D.B x e <;> simp
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.card_filter, ← Finset.card_filter, hrow.2.1, hrow.2.2]
  rfl

/-- The dual (F2) for `Bᵀ` and the words `g`, from (T5). -/
theorem F2_dual (D : O5Data P0 L0 E X) :
    ∀ x x', x ≠ x' → agree D.g x x' + ∑ e, (fun e x => D.B x e) e x * (fun e x => D.B x e) e x' = 5 :=
  fun x x' h => by
    have := D.T5 x x' h
    simp only [agree]
    omega

theorem card_P0 (D : O5Data P0 L0 E X) : Fintype.card P0 = 13 := by
  rw [D.pi0.card_points]; norm_num

/-- Theorem `o5sym` for `O5Data`, first case (automorphism on the rows). -/
theorem o5sym_nine (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) (σ : Equiv.Perm X)
    (ρ : Equiv.Perm E) (hB : ∀ x e, D.B (σ x) (ρ e) = D.B x e) (s : Fin 3 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h9 : σ ^ 9 = 1)
    (hodd : Odd (formRank (form D.B))) (hgt : 9 < formRank (form D.B)) :
    dot3.orthogonal (Wsp D.B) ≤ Wsp D.B ∧
      ∀ x : Fin (formRank (form D.B)) → onePerp E,
        Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form D.B) = ⊤ →
        (∀ c : Fin (formRank (form D.B)) → ZMod 3,
          (∑ i, c i • x i) ∈ LinearMap.ker (form D.B) → c = 0) →
        (Mod3.gram (form D.B) x).det = (-1) ^ ((27 - formRank (form D.B)) / 2) :=
  o5sym_nine_disc D.f D.B hL D.card_X D.F2 D.diag σ ρ hB s hcyc h9 hodd hgt

/-- Theorem `o5sym` for `O5Data`, second case (automorphism on the rows). -/
theorem o5sym_one (D : O5Data P0 L0 E X) (hL : Fintype.card L0 = 13) (σ : Equiv.Perm X)
    (ρ : Equiv.Perm E) (hB : ∀ x e, D.B (σ x) (ρ e) = D.B x e) (s : Fin 1 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h27 : σ ^ 27 = 1)
    (hodd : Odd (formRank (form D.B))) :
    dot3.orthogonal (Wsp D.B) ≤ Wsp D.B ∧
      ∀ x : Fin (formRank (form D.B)) → onePerp E,
        Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form D.B) = ⊤ →
        (∀ c : Fin (formRank (form D.B)) → ZMod 3,
          (∑ i, c i • x i) ∈ LinearMap.ker (form D.B) → c = 0) →
        (Mod3.gram (form D.B) x).det = (-1) ^ ((27 - formRank (form D.B)) / 2) :=
  o5sym_one_disc D.f D.B hL D.card_X D.F2 D.diag σ ρ hB s hcyc h27 hodd

/-- `Bᵀ`, the matrix of the dual plane. -/
def Bt (D : O5Data P0 L0 E X) : E → X → ℕ := fun e x => D.B x e

/-- Theorem `o5sym`, dual side, first case: the column permutation `ρ` has `ρ^9 = 1` and at most
three orbits; `r'` (the rank of `BBᵀ` on `1^⊥ ⊆ 𝔽₃^X`) odd and `> 9`. Then `Bᵀ(1^⊥)` is
coisotropic and `disc = (-1)^((27-r')/2)`. -/
theorem o5sym_nine_dual (D : O5Data P0 L0 E X) (σ : Equiv.Perm X)
    (ρ : Equiv.Perm E) (hB : ∀ x e, D.B (σ x) (ρ e) = D.B x e) (s : Fin 3 → E)
    (hcyc : ∀ e, ∃ i n, e = (ρ ^ n) (s i)) (h9 : ρ ^ 9 = 1)
    (hodd : Odd (formRank (form D.Bt))) (hgt : 9 < formRank (form D.Bt)) :
    dot3.orthogonal (Wsp D.Bt) ≤ Wsp D.Bt ∧
      ∀ x : Fin (formRank (form D.Bt)) → onePerp X,
        Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form D.Bt) = ⊤ →
        (∀ c : Fin (formRank (form D.Bt)) → ZMod 3,
          (∑ i, c i • x i) ∈ LinearMap.ker (form D.Bt) → c = 0) →
        (Mod3.gram (form D.Bt) x).det = (-1) ^ ((27 - formRank (form D.Bt)) / 2) :=
  o5sym_nine_disc D.g D.Bt D.card_P0 D.card_E D.F2_dual D.diag_row ρ σ (fun e x => hB x e) s
    hcyc h9 hodd hgt

/-- Theorem `o5sym`, dual side, second case: `ρ^27 = 1` with one orbit on the columns. -/
theorem o5sym_one_dual (D : O5Data P0 L0 E X) (σ : Equiv.Perm X)
    (ρ : Equiv.Perm E) (hB : ∀ x e, D.B (σ x) (ρ e) = D.B x e) (s : Fin 1 → E)
    (hcyc : ∀ e, ∃ i n, e = (ρ ^ n) (s i)) (h27 : ρ ^ 27 = 1)
    (hodd : Odd (formRank (form D.Bt))) :
    dot3.orthogonal (Wsp D.Bt) ≤ Wsp D.Bt ∧
      ∀ x : Fin (formRank (form D.Bt)) → onePerp X,
        Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (form D.Bt) = ⊤ →
        (∀ c : Fin (formRank (form D.Bt)) → ZMod 3,
          (∑ i, c i • x i) ∈ LinearMap.ker (form D.Bt) → c = 0) →
        (Mod3.gram (form D.Bt) x).det = (-1) ^ ((27 - formRank (form D.Bt)) / 2) :=
  o5sym_one_disc D.g D.Bt D.card_P0 D.card_E D.F2_dual D.diag_row ρ σ (fun e x => hB x e) s
    hcyc h27 hodd

/-- Dual side, "in particular": `r' ≠ 13` (first case). -/
theorem o5sym_nine_dual_ne_13 (D : O5Data P0 L0 E X) (σ : Equiv.Perm X)
    (ρ : Equiv.Perm E) (hB : ∀ x e, D.B (σ x) (ρ e) = D.B x e) (s : Fin 3 → E)
    (hcyc : ∀ e, ∃ i n, e = (ρ ^ n) (s i)) (h9 : ρ ^ 9 = 1) :
    formRank (form D.Bt) ≠ 13 :=
  o5sym_nine_ne_13 D.g D.Bt D.card_P0 D.card_E D.F2_dual D.diag_row ρ σ (fun e x => hB x e) s
    hcyc h9

/-- Dual side, "in particular": `r' ≠ 13` (second case). -/
theorem o5sym_one_dual_ne_13 (D : O5Data P0 L0 E X) (σ : Equiv.Perm X)
    (ρ : Equiv.Perm E) (hB : ∀ x e, D.B (σ x) (ρ e) = D.B x e) (s : Fin 1 → E)
    (hcyc : ∀ e, ∃ i n, e = (ρ ^ n) (s i)) (h27 : ρ ^ 27 = 1) :
    formRank (form D.Bt) ≠ 13 :=
  o5sym_one_ne_13 D.g D.Bt D.card_P0 D.card_E D.F2_dual D.diag_row ρ σ (fun e x => hB x e) s
    hcyc h27

end O5Data

end Order5
end Plane18
