import Plane18.Partial.Order5.W28

/-!
# Order-5 collineations: Lemma `o5red` for the abstract reduced words

Paper `plane18-collineation-groups/paper/main.tex`, Lemma `o5red`, stated for `O5Data` and the
abstract `ReducedWord` of `W28.lean` (the fields `line`, `pencil`, `ext`, `weight`, `eps_eq` are
the conditions on a reduced invariant word). Notation: `d_ℰ = #{L ∈ J : f_ℰ(L) ≠ y_L}` (`dJ`),
`O₁(ℰ) = {𝒳 : B_{𝒳ℰ} = 1}`, `D = {ℰ : d_ℰ odd}` (`Dset`).

* `eps_eq_of_line` ((a)): `ε ≡ |J| (mod 2)` follows from the line conditions (sum over the `13`
  lines; so the field `eps_eq` is redundant).
* `A_eq_or_compl` ((a)): `A` is determined by `J` up to complement (the line conditions give
  `[P ∈ A] ≡ |A| + #{L ∈ J : P ∈ L}` at every point; no rank computation is needed).
* `red_b` ((b)): `d_ℰ + |U ∩ O₁(ℰ)|` is even.
* `card_Dset_le` ((c)): `|D| ≤ 2|U|`.
* `Dset_even_of_closed` ((c)): `D` meets every union of components of `Γ₁` (a set of vertices
  closed under `Γ₁`-adjacency) in an even number of vertices.
* `U_closed_of_J_empty` ((c)): if `J = ∅`, an orbit `ℰ` has both or neither of its two
  `Γ₁`-neighbours in `U` (so `U` is the set of free orbits of a union of components).
* `weight_ge_60_of_J_one` ((c)): `|J| = 1` ⇒ weight `≥ 60` (`A = L₀` or `π₀ ∖ L₀` from the point
  conditions, `|D| = 18`).
* `U_ge_4_of_J_two` ((c)): `|J| = 2` ⇒ `|U| ≥ 4` (`|D| = 18 - 2x`, `x ≤ 5` by the field `T3`,
  i.e. (F4)).

Not formalised here: the existence and uniqueness of the reduced form in a coset `w + Λ`, the
weight minimality, and "`w ∈ Λ` iff `J = U = ∅`"; these concern the code of the plane, which
`O5Data` does not model.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5
namespace O5Data

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  (D : O5Data P0 L0 E X)

/-- `d_ℰ = #{L ∈ J : f_ℰ(L) ≠ y_L}`. -/
noncomputable def dJ (w : ReducedWord D) (e : E) : ℕ := (w.J.filter fun L => D.f e L ≠ w.y L).card

/-- `D = {ℰ : d_ℰ odd}`. -/
noncomputable def Dset (w : ReducedWord D) : Finset E := univ.filter fun e => D.dJ w e % 2 = 1

/-- Lemma `o5red` (a): `ε ≡ |J|`, from the conditions on the lines of `π₀`. -/
theorem eps_eq_of_line (w : ReducedWord D) : w.ε % 2 = w.J.card % 2 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  have hsum : (∑ L, ((w.A.filter fun P => D.pi0.inc P L).card +
      if L ∈ w.J then 1 else 0)) % 2 = (13 * w.ε) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun L _ => w.line L, sum_const, card_univ, hL,
      smul_eq_mul]
  rw [sum_add_distrib, Finset.sum_boole] at hsum
  have h4 : ∑ L, (w.A.filter fun P => D.pi0.inc P L).card = 4 * w.A.card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    have : ∀ P ∈ w.A, (∑ L, if D.pi0.inc P L then 1 else 0) = 4 := by
      intro P _
      rw [← card_filter, D.pi0.card_through]
    rw [Finset.sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  have hJ : ((univ.filter fun L => L ∈ w.J).card : ℕ) = w.J.card := by
    congr 1; ext L; simp
  rw [h4] at hsum
  simp only [Nat.cast_id] at hsum
  rw [hJ] at hsum
  omega

/-- Lemma `o5red` (a): `A` is determined by `J` up to complement. -/
theorem A_eq_or_compl (w w' : ReducedWord D) (hJ : w'.J = w.J) :
    w'.A = w.A ∨ w'.A = univ \ w.A := by
  have key : ∀ P, ((if P ∈ w.A then 1 else 0) + (if P ∈ w'.A then 1 else 0) +
      w.A.card + w'.A.card) % 2 = 0 := by
    intro P
    have h := D.pencil_parity w P
    have h' := D.pencil_parity w' P
    rw [hJ] at h'
    split_ifs at h h' ⊢ <;> omega
  rcases Nat.mod_two_eq_zero_or_one (w.A.card + w'.A.card) with hc | hc
  · left
    ext P
    have := key P
    split_ifs at this with h1 h2 h2 <;> simp_all <;> omega
  · right
    ext P
    have := key P
    simp only [mem_sdiff, mem_univ, true_and]
    split_ifs at this with h1 h2 h2 <;> simp_all <;> omega

/-- Lemma `o5red` (b): `d_ℰ + |U ∩ O₁(ℰ)|` is even. -/
theorem red_b (w : ReducedWord D) (e : E) :
    (D.dJ w e + (w.U.filter fun x => D.B x e = 1).card) % 2 = 0 := by
  have h := w.ext e
  rw [w.eps_eq] at h
  have hsplit := Finset.card_filter_add_card_filter_not (s := w.J) (fun L => D.f e L = w.y L)
  have hB : ∑ x ∈ w.U, D.B x e = (w.U.filter fun x => D.B x e = 1).card +
      2 * (w.U.filter fun x => D.B x e = 2).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := (D.F3_row x).1 e
    interval_cases D.B x e <;> simp
  rw [hB] at h
  unfold dJ
  simp only [ne_eq] at *
  omega

/-- `Σ_ℰ |U ∩ O₁(ℰ)| = 2|U|` (each row of `B` has two entries `1`). -/
lemma sum_card_U_O1 (w : ReducedWord D) :
    ∑ e, (w.U.filter fun x => D.B x e = 1).card = 2 * w.U.card := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  have : ∀ x ∈ w.U, (∑ e, if D.B x e = 1 then 1 else 0) = 2 := by
    intro x _; rw [← card_filter, (D.F3_row x).2.2]
  rw [Finset.sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

/-- Lemma `o5red` (c): `|D| ≤ 2|U|`. -/
theorem card_Dset_le (w : ReducedWord D) : (D.Dset w).card ≤ 2 * w.U.card := by
  rw [← D.sum_card_U_O1 w, Dset, card_eq_sum_ones, sum_filter]
  refine sum_le_sum fun e _ => ?_
  split_ifs with h
  · have := D.red_b w e
    have : (w.U.filter fun x => D.B x e = 1).card ≠ 0 := by omega
    omega
  · exact Nat.zero_le _

/-- Lemma `o5red` (c): `D` meets a union of components of `Γ₁` (a vertex set closed under
`Γ₁`-adjacency) in an even number of vertices. -/
theorem Dset_even_of_closed (w : ReducedWord D) (Xs : Finset X) (Es : Finset E)
    (hE : ∀ e ∈ Es, ∀ x, D.B x e = 1 → x ∈ Xs) (hX : ∀ x ∈ Xs, ∀ e, D.B x e = 1 → e ∈ Es) :
    ((D.Dset w).filter (· ∈ Es)).card % 2 = 0 := by
  -- `Σ_{ℰ ∈ Es} |U ∩ O₁(ℰ)| = 2 |U ∩ Xs|`
  have hsum : ∑ e ∈ Es, (w.U.filter fun x => D.B x e = 1).card =
      2 * (w.U.filter (· ∈ Xs)).card := by
    simp only [card_filter]
    rw [Finset.sum_comm, ← sum_filter_add_sum_filter_not w.U (· ∈ Xs)]
    have h1 : ∀ x ∈ w.U.filter (· ∈ Xs), (∑ e ∈ Es, if D.B x e = 1 then 1 else 0) = 2 := by
      intro x hx
      rw [← card_filter, ← (D.F3_row x).2.2]
      congr 1; ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hX x (mem_filter.mp hx).2 e h, h⟩⟩
    have h2 : ∀ x ∈ w.U.filter (fun x => ¬ x ∈ Xs),
        (∑ e ∈ Es, if D.B x e = 1 then 1 else 0) = 0 := by
      intro x hx
      refine sum_eq_zero fun e he => ?_
      rw [if_neg]
      exact fun h => (mem_filter.mp hx).2 (hE e he x h)
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const_zero, smul_eq_mul, add_zero,
      mul_comm]
    simp [card_filter]
  have hpar : ∀ e, D.dJ w e % 2 = (w.U.filter fun x => D.B x e = 1).card % 2 := by
    intro e; have := D.red_b w e; omega
  have hD : ((D.Dset w).filter (· ∈ Es)).card = ∑ e ∈ Es, D.dJ w e % 2 := by
    have e1 : (D.Dset w).filter (· ∈ Es) = Es.filter fun e => D.dJ w e % 2 = 1 := by
      ext e; simp only [Dset, mem_filter, mem_univ, true_and]; tauto
    rw [e1, card_filter]
    refine sum_congr rfl fun e _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (D.dJ w e) with h | h <;> simp [h]
  rw [hD, sum_congr rfl fun e _ => hpar e, ← Finset.sum_nat_mod, hsum]
  omega

/-- Lemma `o5red` (c): if `J = ∅`, each `ℰ` has both or neither of its `Γ₁`-neighbours in `U`. -/
theorem U_closed_of_J_empty (w : ReducedWord D) (hJ : w.J = ∅) (e : E) {x x' : X}
    (hx : D.B x e = 1) (hx' : D.B x' e = 1) (hxU : x ∈ w.U) : x' ∈ w.U := by
  by_contra hx'U
  have hb := D.red_b w e
  have hd : D.dJ w e = 0 := by simp [dJ, hJ]
  rw [hd, zero_add] at hb
  have hne : x ≠ x' := fun h => hx'U (h ▸ hxU)
  have hsub : (w.U.filter fun y => D.B y e = 1) ⊆ (univ.filter fun y => D.B y e = 1).erase x' := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, mem_erase] at hy ⊢
    exact ⟨fun h => hx'U (h ▸ hy.1), hy.2⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (by simp [hx']), (D.F3_col e).2] at hc
  have hpos : 0 < (w.U.filter fun y => D.B y e = 1).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hxU, hx⟩⟩
  omega

/-- Lemma `o5red` (c): `|J| = 1` gives weight at least `60`. -/
theorem weight_ge_60_of_J_one (w : ReducedWord D) (L1 : L0) (hJ : w.J = {L1}) :
    60 ≤ w.A.card + w.ε + 5 * (w.J.card + w.U.card) := by
  have hε : w.ε = 1 := by rw [w.eps_eq, hJ]; rfl
  -- `A = L₁` or `A = π₀ ∖ L₁`
  have hpt : ∀ P, (w.A.card + 3 * (if P ∈ w.A then 1 else 0) +
      (if D.pi0.inc P L1 then 1 else 0)) % 2 = 0 := by
    intro P
    have h := D.pencil_parity w P
    rw [hJ, filter_singleton] at h
    split_ifs at h ⊢ <;> simp_all
  have hline : (univ.filter fun P => D.pi0.inc P L1).card = 4 := D.pi0.card_on_line L1
  have hP : Fintype.card P0 = 13 := by rw [D.pi0.card_points]; norm_num
  have ha : w.A.card = 4 ∨ w.A.card = 9 := by
    rcases Nat.mod_two_eq_zero_or_one w.A.card with hc | hc
    · left
      have : w.A = univ.filter fun P => D.pi0.inc P L1 := by
        ext P; have := hpt P; simp only [mem_filter, mem_univ, true_and]
        split_ifs at this with h1 h2 h2 <;> simp_all <;> omega
      rw [this, hline]
    · right
      have : w.A = univ.filter fun P => ¬ D.pi0.inc P L1 := by
        ext P; have := hpt P; simp only [mem_filter, mem_univ, true_and]
        split_ifs at this with h1 h2 h2 <;> simp_all <;> omega
      rw [this, filter_not, card_sdiff_of_subset (filter_subset _ _), hline, card_univ, hP]
  -- `|D| = 18`, so `|U| ≥ 9`
  have hD : (D.Dset w).card = 18 := by
    have : D.Dset w = univ.filter fun e => D.f e L1 ≠ w.y L1 := by
      ext e
      simp only [Dset, dJ, hJ, filter_singleton, mem_filter, mem_univ, true_and]
      split_ifs with h <;> simp [h]
    rw [this, filter_not, card_sdiff_of_subset (filter_subset _ _), D.F1, card_univ, D.card_E]
  have hU := D.card_Dset_le w
  rw [hD] at hU
  have hw := w.weight
  rw [hε, hJ, card_singleton] at hw ⊢
  omega

/-- Lemma `o5red` (c): `|J| = 2` gives `|U| ≥ 4` (with (F4) from the field `T3`). -/
theorem U_ge_4_of_J_two (w : ReducedWord D) (L1 L2 : L0) (h12 : L1 ≠ L2)
    (hJ : w.J = {L1, L2}) : 4 ≤ w.U.card := by
  have hx := D.T3 L1 L2 (w.y L1) (w.y L2) h12
  set x := (univ.filter fun e => D.f e L1 = w.y L1 ∧ D.f e L2 = w.y L2).card
  have hx5 : x ≤ 5 := by omega
  have hd : ∀ e, D.dJ w e = (if D.f e L1 ≠ w.y L1 then 1 else 0) +
      (if D.f e L2 ≠ w.y L2 then 1 else 0) := by
    intro e
    rw [dJ, hJ, card_filter, sum_pair h12]
  -- `|D| + 2x = 18`
  have hcount : (D.Dset w).card + 2 * x = 18 := by
    have hpt : ∀ e, (if D.dJ w e % 2 = 1 then 1 else 0) +
        2 * (if D.f e L1 = w.y L1 ∧ D.f e L2 = w.y L2 then 1 else 0) =
        (if D.f e L1 = w.y L1 then 1 else 0) + (if D.f e L2 = w.y L2 then 1 else 0) := by
      intro e; rw [hd e]; split_ifs <;> simp_all
    have h1 := D.F1 L1 (w.y L1)
    have h2 := D.F1 L2 (w.y L2)
    rw [card_filter] at h1 h2
    simp only [x, Dset, card_filter, mul_sum]
    rw [← sum_add_distrib, sum_congr rfl fun e _ => hpt e, sum_add_distrib, h1, h2]
  have hU := D.card_Dset_le w
  omega

end O5Data
end Order5
end Plane18
