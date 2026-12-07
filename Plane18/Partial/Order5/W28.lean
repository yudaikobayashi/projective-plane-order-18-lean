import Plane18.Plane

/-!
# Order-5 collineations: the two reduced invariant words of weight 28 do not exist

Setting (`paper/main.tex`, subsection "Collineations of order 5"; working notes
`code18/theory/shapes_hand/NOTES.md`, re-checked in `verify3/NOTES.md`): `σ` has order `5` in a
plane of order `18`, `π₀ = Fix σ ≅ PG(2,3)`.  The argument below is stated for an abstract
combinatorial configuration `O5Data` that records exactly the data used by the hand argument:

* `pi0` : the fixed subplane, a projective plane of order `3` (points `P0`, lines `L0`);
* `f e L ∈ {0,1,2}` : the label of the orbit on the line `L` of `π₀` met by the exterior line
  orbit `e` (the words of the set `F`);
* `B x e` : the number of points of the free point orbit `x` on a line of `e`;
* `g x P ∈ {0,1,2}` : the class at the fixed point `P` (one of the three `σ`-orbits of lines
  through `P` that are not lines of `π₀`) containing the lines `P q`, `q ∈ x` (tool (T1));
* `lab P L M` : for `P ∉ L`, the label of the orbit on `L` met by the lines of the class `M`
  at `P` (tool (T1): a bijection).

The fields are the properties (F1)–(F3) of Proposition `o5F` and the counting identities
(T1), (T3), (T4), (T5) of the notes; they are consequences of the plane (proved by hand in the
paper / notes), and are taken here as hypotheses.  An invariant word in reduced form
(`ReducedWord`, Lemma `o5red`) is given by `A ⊆ π₀`, `J`, labels `y`, the set `U` of free orbits and
`ε`, with the conditions for the lines of `π₀`, for the lines through a fixed point (tool (T2)),
for the exterior lines, and the weight `≡ 0 (mod 4)` (the code is doubly even).

Main results:

* `O5Data.no_three_lines_one_orbit` : no reduced word with `|J| = 3` and `|U| = 1`
  (this contains the weight-28 shape `J` = triangle, `a = 7`, `ε = 1`, `U = {X}`);
* `O5Data.no_empty_three_orbits` : no reduced word with `J = ∅` and `|U| = 3`
  (the weight-28 shape `J = ∅`, `A = π₀`, `ε = 0`, `U = {X₁,X₂,X₃}`).

Differences to the notes.  Shape 1: the argument only uses `ρ ≤ τ` pointwise at each fixed
point and a pointwise inequality for the words (no case distinction on `k`); it does not need
that `J` is a triangle.  Shape 2: the multiset `{4,4,4,2,2,2}` of `β` and the values
`Σ_{β=4} B_{X_i} = 4`, `Σ_{β=2} B_{X_i} = 2` come from `Σβ = 18`, `Σβ² = 60`, `Σ β B_{X_i} = 20`
(no case distinction (C)/(Z)).
-/

open Finset
open scoped Classical

namespace Plane18
namespace Order5

/-- Number of coordinates (lines of `π₀`) in which two words agree. -/
def agree {E L0 : Type*} [Fintype L0] (f : E → L0 → Fin 3) (e e' : E) : ℕ :=
  (univ.filter fun L => f e L = f e' L).card

/-- The data of a collineation of order `5` used in the hand argument (see the module doc). -/
structure O5Data (P0 L0 E X : Type*) [Fintype P0] [Fintype L0] [Fintype E] [Fintype X] where
  pi0 : ProjectivePlane P0 L0 3
  f : E → L0 → Fin 3
  B : X → E → ℕ
  g : X → P0 → Fin 3
  lab : P0 → L0 → Fin 3 → Fin 3
  /-- (F1): in each coordinate each symbol occurs in exactly `9` words. -/
  F1 : ∀ L y, (univ.filter fun e => f e L = y).card = 9
  /-- (F2): `a(E,E') + (BᵀB)_{EE'} = 5`. -/
  F2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5
  /-- (F3), rows: non-zero entries `2,2,1,1`. -/
  F3_row : ∀ x, (∀ e, B x e ≤ 2) ∧ (univ.filter fun e => B x e = 2).card = 2 ∧
    (univ.filter fun e => B x e = 1).card = 2
  /-- (F3), columns: non-zero entries `2,2,1,1`. -/
  F3_col : ∀ e, (univ.filter fun x => B x e = 2).card = 2 ∧
    (univ.filter fun x => B x e = 1).card = 2
  /-- (T1): for `P ∉ L`, classes at `P` correspond bijectively to labels on `L`. -/
  T1 : ∀ P L, ¬ pi0.inc P L → Function.Bijective (lab P L)
  /-- (T3): `N(L,y;L',y') + #{P ∉ L ∪ L' : (L,y), (L',y') in the same class at P} = 5`. -/
  T3 : ∀ (L L' : L0) (y y' : Fin 3), L ≠ L' →
    (univ.filter fun e => f e L = y ∧ f e L' = y').card +
      (univ.filter fun P => ¬ pi0.inc P L ∧ ¬ pi0.inc P L' ∧
        ∃ M, lab P L M = y ∧ lab P L' M = y').card = 5
  /-- (T4) = (G): `Σ_{f_E(L)=Y} B_XE + #{P ∉ L : the class of X at P has label Y on L} = 5`. -/
  T4 : ∀ (x : X) (L : L0) (Y : Fin 3),
    (∑ e ∈ univ.filter (fun e => f e L = Y), B x e) +
      (univ.filter fun P => ¬ pi0.inc P L ∧ lab P L (g x P) = Y).card = 5
  /-- (T5), dual (F2): `(BBᵀ)_{XX'} + #{P : X, X' in the same class at P} = 5`. -/
  T5 : ∀ x x', x ≠ x' → (∑ e, B x e * B x' e) + (univ.filter fun P => g x P = g x' P).card = 5

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]

/-- A `σ`-invariant word of the extended binary code in reduced form (Lemma `o5red`):
`A = S ∩ π₀`, `J = {L : n_L = 1}` with labels `y`, the free orbits `U`, and `ε`. -/
structure ReducedWord (D : O5Data P0 L0 E X) where
  A : Finset P0
  J : Finset L0
  y : L0 → Fin 3
  U : Finset X
  ε : ℕ
  /-- Lemma `o5red` (a). -/
  eps_eq : ε = J.card % 2
  /-- The weight `a + ε + 5(|J| + |U|)` is `≡ 0 (mod 4)` (doubly even code). -/
  weight : (A.card + ε + 5 * (J.card + U.card)) % 4 = 0
  /-- Lines of `π₀`: `|L ∩ A| + 5 n_L ≡ ε`. -/
  line : ∀ L, ((A.filter fun P => D.pi0.inc P L).card + if L ∈ J then 1 else 0) % 2 = ε
  /-- Lines through a fixed point `P` in the class `M`, tool (T2). -/
  pencil : ∀ P (M : Fin 3), ((if P ∈ A then 1 else 0) +
    (J.filter fun L => ¬ D.pi0.inc P L ∧ D.lab P L M = y L).card +
    (U.filter fun x => D.g x P = M).card) % 2 = ε
  /-- Exterior lines, tool (T6): `agree_J(E) + Σ_{X∈U} B_XE ≡ ε`. -/
  ext : ∀ e, ((J.filter fun L => D.f e L = y L).card + ∑ x ∈ U, D.B x e) % 2 = ε

/-! ### Finite local facts (checked by `decide`) -/

-- the default `Fintype` instance for `∀ i : Fin n` is slow in the kernel
attribute [local instance 10000] Nat.decidableForallFin

lemma local_tri : ∀ (a o0 o1 o2 : Bool) (c0 c1 c2 cx : Fin 3),
    ((if a then 1 else 0) + 1 + ((if o0 then 1 else 0) + (if o1 then 1 else 0) +
      (if o2 then 1 else 0))) % 2 = 0 →
    (∀ M : Fin 3, ((if a then 1 else 0) + ((if o0 = false ∧ M = c0 then 1 else 0) +
      (if o1 = false ∧ M = c1 then 1 else 0) + (if o2 = false ∧ M = c2 then 1 else 0)) +
      (if cx = M then 1 else 0)) % 2 = 1) →
    (if o0 = false ∧ o1 = false ∧ c0 = c1 then 1 else 0) +
      (if o0 = false ∧ o2 = false ∧ c0 = c2 then 1 else 0) +
      (if o1 = false ∧ o2 = false ∧ c1 = c2 then 1 else 0) ≤
    (if o0 = false ∧ cx = c0 then 1 else 0) + (if o1 = false ∧ cx = c1 then 1 else 0) +
      (if o2 = false ∧ cx = c2 then 1 else 0) := by
  decide +kernel

lemma local_distinct : ∀ g0 g1 g2 : Fin 3,
    (∀ M : Fin 3, (1 + ((if g0 = M then 1 else 0) + (if g1 = M then 1 else 0) +
      (if g2 = M then 1 else 0))) % 2 = 0) → g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := by
  decide +kernel

lemma local_one : ∀ g0 g1 g2 c : Fin 3, g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 →
    (if g0 = c then 1 else 0) + (if g1 = c then 1 else 0) + (if g2 = c then 1 else 0) = 1 := by
  decide +kernel

/-- The pointwise inequality for the words in shape 1 (`a = i0+i1+i2` agreements on `J`,
`b = B_XE`, `a + b` odd). -/
lemma word_ineq (i0 i1 i2 b : ℕ) (h0 : i0 ≤ 1) (h1 : i1 ≤ 1) (h2 : i2 ≤ 1) (hb : b ≤ 2)
    (hp : (i0 + i1 + i2 + b) % 2 = 1) :
    2 * (i0 * i1 + i0 * i2 + i1 * i2) + 3 + 4 * (if b = 2 then 1 else 0) ≤
      2 * (i0 * b + i1 * b + i2 * b) + 3 * (i0 + i1 + i2) + 3 * (if b = 1 then 1 else 0) := by
  interval_cases i0 <;> interval_cases i1 <;> interval_cases i2 <;> interval_cases b <;> simp_all

lemma card_filter_image3 {α : Type*} [DecidableEq α] (F : Fin 3 → α) (hF : Function.Injective F)
    (p : α → Prop) [DecidablePred p] :
    ((univ.image F).filter p).card =
      (if p (F 0) then 1 else 0) + (if p (F 1) then 1 else 0) + (if p (F 2) then 1 else 0) := by
  rw [card_filter, sum_image (fun a _ b _ h => hF h), Fin.sum_univ_three]

lemma sum_image3 {α : Type*} [DecidableEq α] (F : Fin 3 → α) (hF : Function.Injective F)
    (h : α → ℕ) : ∑ a ∈ univ.image F, h a = h (F 0) + h (F 1) + h (F 2) := by
  rw [sum_image (fun a _ b _ h => hF h), Fin.sum_univ_three]

namespace O5Data

variable (D : O5Data P0 L0 E X)

/-- The class at `P` of the label `Y` on `L` (for `P ∉ L`). -/
noncomputable def cls (P : P0) (L : L0) (Y : Fin 3) : Fin 3 :=
  if h : ∃ M, D.lab P L M = Y then h.choose else 0

lemma lab_eq_iff {P : P0} {L : L0} (h : ¬ D.pi0.inc P L) (M Y : Fin 3) :
    D.lab P L M = Y ↔ M = D.cls P L Y := by
  have hb := D.T1 P L h
  have hex : ∃ M, D.lab P L M = Y := hb.2 Y
  have hc : D.lab P L (D.cls P L Y) = Y := by
    unfold cls
    split
    · rename_i h'; exact h'.choose_spec
    · rename_i h'; exact absurd hex h'
  constructor
  · intro hM; exact hb.1 (hM.trans hc.symm)
  · rintro rfl; exact hc

include D in
lemma card_E : Fintype.card E = 27 := by
  obtain ⟨L⟩ : Nonempty L0 :=
    Fintype.card_pos_iff.mp (by rw [D.pi0.card_lines]; norm_num)
  have h := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset E)) (t := (univ : Finset (Fin 3)))
    (f := fun e => D.f e L) (fun _ _ => mem_univ _))
  rw [card_univ, Fin.sum_univ_three, D.F1, D.F1, D.F1] at h
  exact h

lemma row_sums (x : X) :
    ∑ e, D.B x e = 6 ∧ ∑ e, D.B x e * D.B x e = 10 := by
  obtain ⟨hle, h2, h1⟩ := D.F3_row x
  have p1 : ∀ e, D.B x e = (if D.B x e = 1 then 1 else 0) + 2 * (if D.B x e = 2 then 1 else 0) := by
    intro e; have := hle e; generalize D.B x e = b at *; interval_cases b <;> simp
  have p2 : ∀ e, D.B x e * D.B x e =
      (if D.B x e = 1 then 1 else 0) + 4 * (if D.B x e = 2 then 1 else 0) := by
    intro e; have := hle e; generalize D.B x e = b at *; interval_cases b <;> simp
  rw [card_filter] at h1 h2
  constructor
  · rw [sum_congr rfl (fun e _ => p1 e), sum_add_distrib, ← mul_sum, h1, h2]; norm_num
  · rw [sum_congr rfl (fun e _ => p2 e), sum_add_distrib, ← mul_sum, h1, h2]; norm_num

/-- Counting the lines through `P`: `Σ_{L ∋ P} |A ∩ L| = |A| + 3 [P ∈ A]`. -/
lemma pencil_count (A : Finset P0) (P : P0) :
    ∑ L ∈ univ.filter (fun L => D.pi0.inc P L), (A.filter fun Q => D.pi0.inc Q L).card =
      A.card + 3 * (if P ∈ A then 1 else 0) := by
  simp_rw [card_filter]
  rw [sum_comm]
  have hQ : ∀ Q ∈ A, (∑ L ∈ univ.filter (fun L => D.pi0.inc P L),
      if D.pi0.inc Q L then 1 else 0) = 1 + (if P = Q then 3 else 0) := by
    intro Q _
    rw [← card_filter, filter_filter, D.pi0.card_lines_through P Q]
    split_ifs <;> rfl
  rw [sum_congr rfl hQ, sum_add_distrib, sum_ite_eq]
  simp only [sum_const, smul_eq_mul, mul_one]
  split_ifs <;> simp

/-- Parity at a fixed point `P`: `|A| + 3[P ∈ A] + #{L ∈ J : P ∈ L} ≡ 0`. -/
lemma pencil_parity (w : ReducedWord D) (P : P0) :
    (w.A.card + 3 * (if P ∈ w.A then 1 else 0) +
      (w.J.filter fun L => D.pi0.inc P L).card) % 2 = 0 := by
  have hsum : (∑ L ∈ univ.filter (fun L => D.pi0.inc P L),
      ((w.A.filter fun Q => D.pi0.inc Q L).card + if L ∈ w.J then 1 else 0)) % 2 = 0 := by
    rw [Finset.sum_nat_mod, sum_congr rfl (fun L _ => w.line L), sum_const,
      D.pi0.card_through P, smul_eq_mul]
    omega
  rw [sum_add_distrib, pencil_count, ← card_filter, filter_filter] at hsum
  have : (univ.filter fun L => D.pi0.inc P L ∧ L ∈ w.J) = w.J.filter fun L => D.pi0.inc P L := by
    ext L; simp [and_comm]
  rw [this] at hsum
  exact hsum

/-! ### Shape 1: `|J| = 3`, `|U| = 1` -/

/-- **Shape 1.** There is no reduced invariant word with three lines in `J` and one free orbit
in `U` (in particular not the weight-28 word with `J` a triangle, `a = 7`, `ε = 1`). -/
theorem no_three_lines_one_orbit (w : ReducedWord D) (Lf : Fin 3 → L0)
    (hLf : Function.Injective Lf) (hJ : w.J = univ.image Lf) (x : X) (hU : w.U = {x}) :
    False := by
  have hJc : w.J.card = 3 := by rw [hJ, card_image_of_injective _ hLf]; simp
  have hε : w.ε = 1 := by rw [w.eps_eq, hJc]
  have hUc : w.U.card = 1 := by rw [hU]; simp
  have hAodd : w.A.card % 2 = 1 := by
    have := w.weight; rw [hε, hJc, hUc] at this; omega
  -- notation
  let I : Fin 3 → E → ℕ := fun i e => if D.f e (Lf i) = w.y (Lf i) then 1 else 0
  have hI1 : ∀ i e, I i e ≤ 1 := by intro i e; simp only [I]; split_ifs <;> omega
  -- exterior lines
  have hext : ∀ e, (I 0 e + I 1 e + I 2 e + D.B x e) % 2 = 1 := by
    intro e; have := w.ext e
    rw [hJ, card_filter_image3 _ hLf, hU, sum_singleton, hε] at this; exact this
  -- (F1)
  have hF1 : ∀ i, ∑ e, I i e = 9 := by
    intro i; simp only [I]; rw [← card_filter]; exact D.F1 _ _
  -- (T3)
  let R : Fin 3 → Fin 3 → ℕ := fun i j => (univ.filter fun P =>
    ¬ D.pi0.inc P (Lf i) ∧ ¬ D.pi0.inc P (Lf j) ∧
      ∃ M, D.lab P (Lf i) M = w.y (Lf i) ∧ D.lab P (Lf j) M = w.y (Lf j)).card
  have hN : ∀ i j, i ≠ j → ∑ e, I i e * I j e + R i j = 5 := by
    intro i j hij
    have h := D.T3 (Lf i) (Lf j) (w.y (Lf i)) (w.y (Lf j)) (hLf.ne hij)
    rw [card_filter] at h
    convert h using 2
    apply sum_congr rfl; intro e _; simp only [I]; split_ifs <;> simp_all
  -- (T4)
  let T : Fin 3 → ℕ := fun i => (univ.filter fun P =>
    ¬ D.pi0.inc P (Lf i) ∧ D.lab P (Lf i) (D.g x P) = w.y (Lf i)).card
  have hS : ∀ i, ∑ e, I i e * D.B x e + T i = 5 := by
    intro i
    have h := D.T4 x (Lf i) (w.y (Lf i))
    rw [sum_filter] at h
    convert h using 2
    apply sum_congr rfl; intro e _; simp only [I]; split_ifs <;> simp
  -- the local inequality at every fixed point: ρ ≤ τ
  have hloc : R 0 1 + R 0 2 + R 1 2 ≤ T 0 + T 1 + T 2 := by
    simp only [R, T, card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro P _
    have hpar := D.pencil_parity w P
    rw [hJ, card_filter_image3 _ hLf] at hpar
    have hpen : ∀ M : Fin 3, ((if P ∈ w.A then 1 else 0) +
        ((if ¬ D.pi0.inc P (Lf 0) ∧ M = D.cls P (Lf 0) (w.y (Lf 0)) then 1 else 0) +
          (if ¬ D.pi0.inc P (Lf 1) ∧ M = D.cls P (Lf 1) (w.y (Lf 1)) then 1 else 0) +
          (if ¬ D.pi0.inc P (Lf 2) ∧ M = D.cls P (Lf 2) (w.y (Lf 2)) then 1 else 0)) +
        (if D.g x P = M then 1 else 0)) % 2 = 1 := by
      intro M
      have h := w.pencil P M
      rw [hJ, card_filter_image3 _ hLf, hU, hε, filter_singleton] at h
      convert h using 4
      · congr 1; congr 1
        · by_cases ho : D.pi0.inc P (Lf 0)
          · simp [ho]
          · simp [ho, D.lab_eq_iff ho]
        · by_cases ho : D.pi0.inc P (Lf 1)
          · simp [ho]
          · simp [ho, D.lab_eq_iff ho]
        · by_cases ho : D.pi0.inc P (Lf 2)
          · simp [ho]
          · simp [ho, D.lab_eq_iff ho]
      · split_ifs <;> simp
    have key := local_tri (decide (P ∈ w.A)) (decide (D.pi0.inc P (Lf 0)))
      (decide (D.pi0.inc P (Lf 1))) (decide (D.pi0.inc P (Lf 2)))
      (D.cls P (Lf 0) (w.y (Lf 0))) (D.cls P (Lf 1) (w.y (Lf 1))) (D.cls P (Lf 2) (w.y (Lf 2)))
      (D.g x P)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at key
    have key' := key (by omega) hpen
    have e1 : ∀ i j : Fin 3, (if ¬ D.pi0.inc P (Lf i) ∧ ¬ D.pi0.inc P (Lf j) ∧
        ∃ M, D.lab P (Lf i) M = w.y (Lf i) ∧ D.lab P (Lf j) M = w.y (Lf j) then 1 else 0) =
        (if ¬ D.pi0.inc P (Lf i) ∧ ¬ D.pi0.inc P (Lf j) ∧
          D.cls P (Lf i) (w.y (Lf i)) = D.cls P (Lf j) (w.y (Lf j)) then 1 else 0) := by
      intro i j
      by_cases hi : D.pi0.inc P (Lf i)
      · simp [hi]
      by_cases hj : D.pi0.inc P (Lf j)
      · simp [hj]
      simp only [hi, hj, not_false_eq_true, true_and, D.lab_eq_iff hi, D.lab_eq_iff hj,
        exists_eq_left]
    have e2 : ∀ i : Fin 3, (if ¬ D.pi0.inc P (Lf i) ∧
        D.lab P (Lf i) (D.g x P) = w.y (Lf i) then 1 else 0) =
        (if ¬ D.pi0.inc P (Lf i) ∧ D.g x P = D.cls P (Lf i) (w.y (Lf i)) then 1 else 0) := by
      intro i
      by_cases hi : D.pi0.inc P (Lf i)
      · simp [hi]
      simp only [hi, not_false_eq_true, true_and, D.lab_eq_iff hi]
    rw [e1, e1, e1, e2, e2, e2]
    exact key'
  -- the word inequality summed over all exterior line orbits
  have hsum := sum_le_sum (s := (univ : Finset E)) (fun e _ => word_ineq (I 0 e) (I 1 e) (I 2 e)
    (D.B x e) (hI1 0 e) (hI1 1 e) (hI1 2 e) ((D.F3_row x).1 e) (hext e))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at hsum
  have h2 : ∑ e, (if D.B x e = 2 then 1 else 0) = 2 := by
    rw [← card_filter]; exact (D.F3_row x).2.1
  have h1 : ∑ e, (if D.B x e = 1 then 1 else 0) = 2 := by
    rw [← card_filter]; exact (D.F3_row x).2.2
  rw [h1, h2, D.card_E, hF1, hF1, hF1] at hsum
  have := hN 0 1 (by decide); have := hN 0 2 (by decide); have := hN 1 2 (by decide)
  have := hS 0; have := hS 1; have := hS 2
  omega

/-! ### Shape 2: `J = ∅`, `|U| = 3` -/

/-- **Shape 2.** There is no reduced invariant word with `J = ∅` and three free orbits in `U`
(the weight-28 word with `A = π₀`, `ε = 0`). -/
theorem no_empty_three_orbits (w : ReducedWord D) (hJ : w.J = ∅) (Xf : Fin 3 → X)
    (hXf : Function.Injective Xf) (hU : w.U = univ.image Xf) : False := by
  have hε : w.ε = 0 := by rw [w.eps_eq, hJ]; rfl
  have hUc : w.U.card = 3 := by rw [hU, card_image_of_injective _ hXf]; simp
  have hAodd : w.A.card % 2 = 1 := by
    have := w.weight; rw [hε, hJ, hUc] at this; simp at this; omega
  -- every fixed point lies in `A`
  have hA : ∀ P, P ∈ w.A := by
    intro P
    have h := D.pencil_parity w P
    rw [hJ, filter_empty, card_empty] at h
    by_contra hP; simp [hP] at h; omega
  -- the three free orbits are in different classes at every fixed point
  have hdist : ∀ P, D.g (Xf 0) P ≠ D.g (Xf 1) P ∧ D.g (Xf 0) P ≠ D.g (Xf 2) P ∧
      D.g (Xf 1) P ≠ D.g (Xf 2) P := by
    intro P
    apply local_distinct
    intro M
    have h := w.pencil P M
    rw [hJ, filter_empty, card_empty, hU, card_filter_image3 _ hXf, hε] at h
    simpa [hA P] using h
  -- Gram matrix of the three rows
  have hgram : ∀ i j, i ≠ j → ∑ e, D.B (Xf i) e * D.B (Xf j) e = 5 := by
    intro i j hij
    have h := D.T5 (Xf i) (Xf j) (hXf.ne hij)
    have h0 : (univ.filter fun P => D.g (Xf i) P = D.g (Xf j) P).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro P _
      obtain ⟨d1, d2, d3⟩ := hdist P
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | exact d1
        | exact d2
        | exact d3
        | exact fun h => d1 h.symm
        | exact fun h => d2 h.symm
        | exact fun h => d3 h.symm
    omega
  have g01 := hgram 0 1 (by decide); have g02 := hgram 0 2 (by decide)
  have g12 := hgram 1 2 (by decide)
  obtain ⟨r0, s0⟩ := D.row_sums (Xf 0)
  obtain ⟨r1, s1⟩ := D.row_sums (Xf 1)
  obtain ⟨r2, s2⟩ := D.row_sums (Xf 2)
  -- β
  let β : E → ℕ := fun e => D.B (Xf 0) e + D.B (Xf 1) e + D.B (Xf 2) e
  have hβ : ∀ e, β e = 0 ∨ β e = 2 ∨ β e = 4 := by
    intro e
    have hev : (D.B (Xf 0) e + D.B (Xf 1) e + D.B (Xf 2) e) % 2 = 0 := by
      have h := w.ext e
      rw [hJ, filter_empty, card_empty, hU, sum_image3 _ hXf, hε] at h
      simpa using h
    have l0 := (D.F3_row (Xf 0)).1 e; have l1 := (D.F3_row (Xf 1)).1 e
    have l2 := (D.F3_row (Xf 2)).1 e
    have hnot : ¬ (D.B (Xf 0) e = 2 ∧ D.B (Xf 1) e = 2 ∧ D.B (Xf 2) e = 2) := by
      rintro ⟨h0, h1, h2⟩
      have hsub : univ.image Xf ⊆ univ.filter fun x => D.B x e = 2 := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        simp only [mem_filter, mem_univ, true_and]
        fin_cases i <;> assumption
      have := card_le_card hsub
      rw [card_image_of_injective _ hXf, (D.F3_col e).1] at this
      simp at this
    simp only [β]; omega
  have hB0 : ∀ e, β e = 0 → D.B (Xf 0) e = 0 ∧ D.B (Xf 1) e = 0 ∧ D.B (Xf 2) e = 0 := by
    intro e h; simp only [β] at h; omega
  -- splitting a sum according to β ∈ {2, 4}
  have split : ∀ (s : Finset E) (h : E → ℕ), (∀ e, β e = 0 → h e = 0) →
      ∑ e ∈ s, h e = ∑ e ∈ s.filter (fun e => β e = 2), h e +
        ∑ e ∈ s.filter (fun e => β e = 4), h e := by
    intro s h hz
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro e _
    rcases hβ e with h' | h' | h'
    · simp [h', hz e h']
    · simp [h']
    · simp [h']
  set S2 := univ.filter fun e => β e = 2
  set S4 := univ.filter fun e => β e = 4
  have onS2 : ∀ (h : E → ℕ), ∑ e ∈ S2, β e * h e = 2 * ∑ e ∈ S2, h e := by
    intro h; rw [mul_sum]; apply sum_congr rfl; intro e he
    rw [(mem_filter.mp he).2]
  have onS4 : ∀ (h : E → ℕ), ∑ e ∈ S4, β e * h e = 4 * ∑ e ∈ S4, h e := by
    intro h; rw [mul_sum]; apply sum_congr rfl; intro e he
    rw [(mem_filter.mp he).2]
  -- sizes of S2 and S4
  have hsb : ∑ e, β e = 18 := by
    simp only [β, sum_add_distrib]; omega
  have hsb2 : ∑ e, β e * β e = 60 := by
    have : ∀ e, β e * β e = D.B (Xf 0) e * D.B (Xf 0) e + D.B (Xf 1) e * D.B (Xf 1) e + D.B (Xf 2) e * D.B (Xf 2) e + 2 * (D.B (Xf 0) e * D.B (Xf 1) e) +
        2 * (D.B (Xf 0) e * D.B (Xf 2) e) + 2 * (D.B (Xf 1) e * D.B (Xf 2) e) := by intro e; simp only [β]; ring
    rw [sum_congr rfl (fun e _ => this e)]
    simp only [sum_add_distrib, ← mul_sum]
    omega
  have c1 := split univ (fun e => β e * 1) (fun e h => by simp [h])
  have c2 := split univ (fun e => β e * β e) (fun e h => by simp [h])
  rw [onS2, onS4] at c1 c2
  simp only [mul_one] at c1
  simp only [sum_const, smul_eq_mul, mul_one] at c1 c2
  rw [hsb] at c1
  rw [hsb2] at c2
  -- careful: `c2` now mentions sums of `β` over `S2`, `S4`
  have c2' : ∑ e ∈ S2, β e = 2 * S2.card := by
    rw [sum_congr rfl (fun e he => (mem_filter.mp he).2), sum_const, smul_eq_mul, mul_comm]
  have c4' : ∑ e ∈ S4, β e = 4 * S4.card := by
    rw [sum_congr rfl (fun e he => (mem_filter.mp he).2), sum_const, smul_eq_mul, mul_comm]
  rw [c2', c4'] at c2
  have hn2 : S2.card = 3 := by omega
  have hn4 : S4.card = 3 := by omega
  -- p_i, q_i
  have pq : ∀ i : Fin 3, ∑ e ∈ S2, D.B (Xf i) e = 2 ∧ ∑ e ∈ S4, D.B (Xf i) e = 4 := by
    intro i
    have hz : ∀ e, β e = 0 → D.B (Xf i) e = 0 := by
      intro e h
      obtain ⟨z0, z1, z2⟩ := hB0 e h
      fin_cases i
      · exact z0
      · exact z1
      · exact z2
    have d1 : ∑ e, D.B (Xf i) e = ∑ e ∈ S2, D.B (Xf i) e + ∑ e ∈ S4, D.B (Xf i) e :=
      split univ (fun e => D.B (Xf i) e) hz
    have d2 : ∑ e, β e * D.B (Xf i) e =
        ∑ e ∈ S2, β e * D.B (Xf i) e + ∑ e ∈ S4, β e * D.B (Xf i) e :=
      split univ (fun e => β e * D.B (Xf i) e) (fun e h => by simp [h])
    rw [onS2, onS4] at d2
    have r : ∑ e, D.B (Xf i) e = 6 := (D.row_sums (Xf i)).1
    have t : ∑ e, β e * D.B (Xf i) e = 20 := by
      fin_cases i
      · have : ∀ e, β e * D.B (Xf 0) e = D.B (Xf 0) e * D.B (Xf 0) e + D.B (Xf 0) e * D.B (Xf 1) e + D.B (Xf 0) e * D.B (Xf 2) e := by
          intro e; simp only [β]; ring
        show ∑ e, β e * D.B (Xf 0) e = 20
        rw [sum_congr rfl (fun e _ => this e), sum_add_distrib, sum_add_distrib]; omega
      · have : ∀ e, β e * D.B (Xf 1) e = D.B (Xf 0) e * D.B (Xf 1) e + D.B (Xf 1) e * D.B (Xf 1) e + D.B (Xf 1) e * D.B (Xf 2) e := by
          intro e; simp only [β]; ring
        show ∑ e, β e * D.B (Xf 1) e = 20
        rw [sum_congr rfl (fun e _ => this e), sum_add_distrib, sum_add_distrib]; omega
      · have : ∀ e, β e * D.B (Xf 2) e = D.B (Xf 0) e * D.B (Xf 2) e + D.B (Xf 1) e * D.B (Xf 2) e + D.B (Xf 2) e * D.B (Xf 2) e := by
          intro e; simp only [β]; ring
        show ∑ e, β e * D.B (Xf 2) e = 20
        rw [sum_congr rfl (fun e _ => this e), sum_add_distrib, sum_add_distrib]; omega
    omega
  -- (T4) summed over `U`: in each coordinate the words with a given label have `Σ β = 6`
  have hcoord : ∀ (L : L0) (Y : Fin 3), ∑ e ∈ univ.filter (fun e => D.f e L = Y), β e = 6 := by
    intro L Y
    have t0 := D.T4 (Xf 0) L Y; have t1 := D.T4 (Xf 1) L Y; have t2 := D.T4 (Xf 2) L Y
    have hcnt : (univ.filter fun P => ¬ D.pi0.inc P L ∧ D.lab P L (D.g (Xf 0) P) = Y).card +
        (univ.filter fun P => ¬ D.pi0.inc P L ∧ D.lab P L (D.g (Xf 1) P) = Y).card +
        (univ.filter fun P => ¬ D.pi0.inc P L ∧ D.lab P L (D.g (Xf 2) P) = Y).card = 9 := by
      have hoff : (univ.filter fun P => ¬ D.pi0.inc P L).card = 9 := by
        have := card_filter_add_card_filter_not (s := (univ : Finset P0))
          (fun P => D.pi0.inc P L)
        rw [D.pi0.card_on_line, card_univ, D.pi0.card_points] at this
        omega
      rw [← hoff]
      simp only [card_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro P _
      by_cases ho : D.pi0.inc P L
      · simp [ho]
      · simp only [ho, not_false_eq_true, true_and, D.lab_eq_iff ho, ite_true]
        obtain ⟨d01, d02, d12⟩ := hdist P
        exact local_one _ _ _ _ d01 d02 d12
    simp only [β, sum_add_distrib]
    omega
  -- for a word `w` with `β = 4`, each coordinate has exactly one `β = 2` word agreeing with it
  have hone : ∀ v ∈ S4, ∀ L : L0, (S2.filter fun u => D.f v L = D.f u L).card = 1 := by
    intro v hv L
    have h := hcoord L (D.f v L)
    rw [split _ β (fun e h => h)] at h
    have a2 : ∑ e ∈ (univ.filter fun e => D.f e L = D.f v L).filter (fun e => β e = 2), β e =
        2 * (S2.filter fun u => D.f v L = D.f u L).card := by
      rw [sum_congr rfl (fun e he => (mem_filter.mp he).2), sum_const, smul_eq_mul, mul_comm]
      congr 2; ext u; simp [S2, and_comm, eq_comm]
    have a4 : ∑ e ∈ (univ.filter fun e => D.f e L = D.f v L).filter (fun e => β e = 4), β e =
        4 * ((univ.filter fun e => D.f e L = D.f v L).filter (fun e => β e = 4)).card := by
      rw [sum_congr rfl (fun e he => (mem_filter.mp he).2), sum_const, smul_eq_mul, mul_comm]
    have hpos : 0 < ((univ.filter fun e => D.f e L = D.f v L).filter (fun e => β e = 4)).card :=
      card_pos.mpr ⟨v, by simp [(mem_filter.mp hv).2]⟩
    omega
  -- Σ_{u ∈ S2} a(v,u) = 13 for `v ∈ S4`
  have hagree : ∀ v ∈ S4, ∑ u ∈ S2, agree D.f v u = 13 := by
    intro v hv
    simp only [agree, card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [sum_congr rfl (fun L _ => hone v hv L), sum_const, card_univ, D.pi0.card_lines]
    rfl
  -- (F2) bound for `v ∈ S4`, `u ∈ S2`
  have hF2 : ∀ v ∈ S4, ∀ u ∈ S2, agree D.f v u + (D.B (Xf 0) v * D.B (Xf 0) u + D.B (Xf 1) v * D.B (Xf 1) u + D.B (Xf 2) v * D.B (Xf 2) u) ≤ 5 := by
    intro v hv u hu
    have hne : v ≠ u := by
      rintro rfl; have := (mem_filter.mp hv).2; have := (mem_filter.mp hu).2; omega
    have h := D.F2 v u hne
    have hle : ∑ x ∈ univ.image Xf, D.B x v * D.B x u ≤ ∑ x, D.B x v * D.B x u :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_image3 _ hXf] at hle
    omega
  have htot := sum_le_sum (fun v hv => sum_le_sum (fun u hu => hF2 v hv u hu))
  simp only [sum_add_distrib, sum_const, smul_eq_mul, hn2, hn4] at htot
  rw [sum_congr rfl hagree, sum_const, hn4, smul_eq_mul] at htot
  simp only [← sum_mul_sum] at htot
  obtain ⟨q0, p0⟩ := pq 0; obtain ⟨q1, p1⟩ := pq 1; obtain ⟨q2, p2⟩ := pq 2
  rw [p0, p1, p2, q0, q1, q2] at htot
  omega

end O5Data

end Order5
end Plane18
