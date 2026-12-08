import Plane18.Partial.Order5.C15Elation

/-!
# Order-5 collineations: the clique bounds of Proposition `o5spec`

Paper `plane18-collineation-groups/paper/main.tex`, Proposition `o5spec`: no `8` words pairwise
agree in `5` coordinates, no `4` words pairwise agree in at most `1` coordinate, and no `5` words
pairwise agree in at most `2` coordinates.

The paper uses `1_Sᵀ Q 1_S ≥ 0` (`Q = Π₁ A Π₁`, `A = YYᵀ`) and `‖B 1_S‖² ≥ (6|S|)²/27`. Here both
are elementary counts, for a set `S` of words and `s = |S|`, with the double sums over ordered
pairs including the diagonal:

* `sum_agree_ge` (only `|L0| = 13`): `13 s² ≤ 3 Σ_{ℰ,ℰ'∈S} a(ℰ,ℰ')`, since
  `Σ a = Σ_L Σ_y n_{L,y}²` with `Σ_y n_{L,y} = s` (Cauchy–Schwarz over the three symbols);
* `O5Data.sum_BtB_ge`: `36 s² ≤ 27 Σ_{ℰ,ℰ'∈S} (BᵀB)_{ℰℰ'} = 27 ‖B 1_S‖²` (column sums `6`, `|X| = 27`);
* `O5Data.sum_total`: `Σ_{ℰ,ℰ'∈S} (a + (BᵀB)) = s (5 s + 18)` ((F2) off the diagonal, `13 + 10` on it);
* `O5Data.o5spec_five` (`a = 5` on all pairs ⇒ `s ≤ 7`), `O5Data.o5spec_one` (`a ≤ 1` ⇒ `s ≤ 3`),
  `O5Data.o5spec_two` (`a ≤ 2` ⇒ `s ≤ 4`).

Not formalised: `c₂(ℰ) ≤ 195` (needs `Q² ⪯ 18 Q`, a spectral argument).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5

section Words

variable {E L0 : Type*} [Fintype L0] [DecidableEq E]

lemma sum_sum_ite_eq (g : E → Fin 3) (S : Finset E) :
    ∑ e ∈ S, ∑ e' ∈ S, (if g e = g e' then 1 else 0) =
      ∑ y : Fin 3, (S.filter fun e => g e = y).card ^ 2 := by
  have h1 : ∀ e, ∑ e' ∈ S, (if g e = g e' then 1 else 0) =
      (S.filter fun e' => g e' = g e).card := by
    intro e
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun e' _ => by simp only [eq_comm]
  rw [Finset.sum_congr rfl (fun e _ => h1 e),
    ← Finset.sum_fiberwise' S g (fun y => (S.filter fun e' => g e' = y).card)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, smul_eq_mul, sq]

lemma sum_fiber_card (g : E → Fin 3) (S : Finset E) :
    ∑ y : Fin 3, (S.filter fun e => g e = y).card = S.card := by
  have := Finset.sum_fiberwise' S g (fun _ => (1 : ℕ))
  simpa using this

/-- `Σ_{ℰ,ℰ'∈S} a(ℰ,ℰ') = Σ_L Σ_y n_{L,y}²`. -/
lemma sum_agree_eq (f : E → L0 → Fin 3) (S : Finset E) :
    ∑ e ∈ S, ∑ e' ∈ S, agree f e e' =
      ∑ L, ∑ y : Fin 3, (S.filter fun e => f e L = y).card ^ 2 := by
  simp only [agree, Finset.card_filter]
  calc ∑ e ∈ S, ∑ e' ∈ S, ∑ L, (if f e L = f e' L then 1 else 0)
      = ∑ e ∈ S, ∑ L, ∑ e' ∈ S, (if f e L = f e' L then 1 else 0) :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ L, ∑ e ∈ S, ∑ e' ∈ S, (if f e L = f e' L then 1 else 0) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [sum_sum_ite_eq (fun e => f e L) S]
      simp only [Finset.card_filter]

/-- `13 s² ≤ 3 Σ_{ℰ,ℰ'∈S} a(ℰ,ℰ')` for words of length `13` (no other condition). -/
theorem sum_agree_ge (f : E → L0 → Fin 3) (hL : Fintype.card L0 = 13) (S : Finset E) :
    13 * S.card ^ 2 ≤ 3 * ∑ e ∈ S, ∑ e' ∈ S, agree f e e' := by
  rw [sum_agree_eq, Finset.mul_sum]
  have hL' : 13 * S.card ^ 2 = ∑ _L : L0, S.card ^ 2 := by
    rw [Finset.sum_const, card_univ, hL, smul_eq_mul]
  rw [hL']
  refine Finset.sum_le_sum fun L _ => ?_
  have h := sum_fiber_card (fun e => f e L) S
  simp only [Fin.sum_univ_three] at h ⊢
  rw [← h]
  nlinarith [sq_nonneg ((S.filter fun e => f e L = 0).card - (S.filter fun e => f e L = 1).card : ℤ),
    sq_nonneg ((S.filter fun e => f e L = 1).card - (S.filter fun e => f e L = 2).card : ℤ),
    sq_nonneg ((S.filter fun e => f e L = 0).card - (S.filter fun e => f e L = 2).card : ℤ)]

/-- If all pairs of distinct words of `S` agree in at most `k` coordinates, then
`Σ_{ℰ,ℰ'∈S} a ≤ s (13 + (s - 1) k)`. -/
lemma sum_agree_le (f : E → L0 → Fin 3) (hL : Fintype.card L0 = 13) (S : Finset E) (k : ℕ)
    (hk : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → agree f e e' ≤ k) :
    ∑ e ∈ S, ∑ e' ∈ S, agree f e e' ≤ S.card * (13 + (S.card - 1) * k) := by
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← Finset.add_sum_erase S _ he]
  have hd : agree f e e = 13 := by simp [agree, hL]
  have : ∑ e' ∈ S.erase e, agree f e e' ≤ ∑ _e' ∈ S.erase e, k :=
    Finset.sum_le_sum fun e' he' => hk e he e' (Finset.mem_of_mem_erase he')
      (Finset.ne_of_mem_erase he').symm
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem he] at this
  omega

end Words

namespace O5Data

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq E] [DecidableEq X]

/-- `36 s² ≤ 27 ‖B 1_S‖² = 27 Σ_{ℰ,ℰ'∈S} (BᵀB)_{ℰℰ'}`. -/
theorem sum_BtB_ge (D : O5Data P0 L0 E X) (S : Finset E) :
    36 * S.card ^ 2 ≤ 27 * ∑ e ∈ S, ∑ e' ∈ S, ∑ x, D.B x e * D.B x e' := by
  have hle : ∀ x e, D.B x e ≤ 2 := fun x => (D.F3_row x).1
  have hcol : ∀ e, ∑ x, D.B x e = 6 := fun e => col_sum D.B hle e (D.F3_col e)
  have hsq : ∑ e ∈ S, ∑ e' ∈ S, ∑ x, D.B x e * D.B x e' = ∑ x, (∑ e ∈ S, D.B x e) ^ 2 := by
    calc ∑ e ∈ S, ∑ e' ∈ S, ∑ x, D.B x e * D.B x e'
        = ∑ e ∈ S, ∑ x, ∑ e' ∈ S, D.B x e * D.B x e' :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ x, ∑ e ∈ S, ∑ e' ∈ S, D.B x e * D.B x e' := Finset.sum_comm
      _ = _ := by simp only [sq, Finset.sum_mul_sum]
  have htot : ∑ x, ∑ e ∈ S, D.B x e = 6 * S.card := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => hcol e, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset X)) (f := fun x => ∑ e ∈ S, D.B x e)
  rw [htot, card_univ, D.card_X] at hcs
  rw [hsq]
  calc 36 * S.card ^ 2 = (6 * S.card) ^ 2 := by ring
    _ ≤ _ := hcs

/-- `Σ_{ℰ,ℰ'∈S} (a(ℰ,ℰ') + (BᵀB)_{ℰℰ'}) = s (5 s + 18)`. -/
theorem sum_total (D : O5Data P0 L0 E X) (S : Finset E) :
    ∑ e ∈ S, ∑ e' ∈ S, (agree D.f e e' + ∑ x, D.B x e * D.B x e') =
      S.card * (5 * S.card + 18) := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.add_sum_erase S _ he]
  have hd : agree D.f e e = 13 := by simp [agree, hL]
  rw [hd, D.diag e, Finset.sum_congr rfl fun e' he' =>
    D.F2 e e' (Finset.ne_of_mem_erase he').symm, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem he]
  have : 1 ≤ S.card := Finset.card_pos.2 ⟨e, he⟩
  omega

/-- Proposition `o5spec`: no `8` words pairwise agree in `5` coordinates. -/
theorem o5spec_five (D : O5Data P0 L0 E X) (S : Finset E)
    (hS : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → agree D.f e e' = 5) : S.card ≤ 7 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  have hA : ∑ e ∈ S, ∑ e' ∈ S, agree D.f e e' = S.card * (13 + (S.card - 1) * 5) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.add_sum_erase S _ he]
    have hd : agree D.f e e = 13 := by simp [agree, hL]
    rw [hd, Finset.sum_congr rfl fun e' he' => hS e he e' (Finset.mem_of_mem_erase he')
      (Finset.ne_of_mem_erase he').symm, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem he]
  have hT := D.sum_total S
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_add_distrib, Finset.sum_add_distrib, hA] at hT
  have hB := D.sum_BtB_ge S
  rcases Nat.eq_zero_or_eq_succ_pred S.card with h | h
  · omega
  · rw [h] at hT hB ⊢
    simp only [Nat.succ_sub_one] at hT
    nlinarith

/-- Proposition `o5spec`: no `4` words pairwise agree in at most `1` coordinate. -/
theorem o5spec_one (D : O5Data P0 L0 E X) (S : Finset E)
    (hS : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → agree D.f e e' ≤ 1) : S.card ≤ 3 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  have h1 := sum_agree_ge D.f hL S
  have h2 := sum_agree_le D.f hL S 1 hS
  rcases Nat.eq_zero_or_eq_succ_pred S.card with h | h
  · omega
  · rw [h] at h1 h2 ⊢
    simp only [Nat.succ_sub_one] at h2
    nlinarith

/-- Proposition `o5spec`: no `5` words pairwise agree in at most `2` coordinates. -/
theorem o5spec_two (D : O5Data P0 L0 E X) (S : Finset E)
    (hS : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → agree D.f e e' ≤ 2) : S.card ≤ 4 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  have h1 := sum_agree_ge D.f hL S
  have h2 := sum_agree_le D.f hL S 2 hS
  rcases Nat.eq_zero_or_eq_succ_pred S.card with h | h
  · omega
  · rw [h] at h1 h2 ⊢
    simp only [Nat.succ_sub_one] at h2
    nlinarith

end O5Data

end Order5
end Plane18
