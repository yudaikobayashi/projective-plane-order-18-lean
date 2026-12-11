import Plane18.Order5Types.Check

/-!
# Order-5 collineations: `c₂(ℰ) ≤ 186` for every word (16 of the 32 types are impossible)

Working notes `code18/theory/o5RF/NOTES.md` §0, §2, §4; setting of the paper
`plane18-collineation-groups/paper/main.tex`, Proposition `o5F`.

Hypotheses (only these are used): words `f : E → L0 → Fin 3` with `|L0| = 13`, `|E| = 27`, a matrix
`B : X → E → ℕ` with (F3) on rows and columns (non-zero entries `2,2,1,1`, all entries `≤ 2`) and
(F2) `a(ℰ,ℰ') + (BᵀB)_{ℰℰ'} = 5` for `ℰ ≠ ℰ'`.  (F1) and (F4) and the dual (F2) are not used.

* `exists_slots` : the four rows of `ℰ` and their `12` further non-zero entries (the slots of
  `Check.lean`);
* `c2_le_186` : `c₂(ℰ) = Σ_{ℰ' ≠ ℰ} C(a(ℰ,ℰ'), 2) ≤ 186`, by `checkFun_of` (the finite check) and
  Lemma PHE (`phe`) for the set of partners it returns;
* `c5_le_18` : at most `18` words agree with `ℰ` in `5` coordinates (the hand lemma "every word has
  at least `8` partners with `δ > 0`" of `o5pbmin`, here as a corollary of the check);
* `O5Data.c2_le_186` : the same for the abstract configuration `O5Data` of `W28.lean`.

Since the `32` possible multisets `{a(ℰ,ℰ')}` of (F3) have `c₂ ∈ {…, 186, 188, …}`, `c₂ ≤ 186`
says that the `16` types `11–17, 22–26, 28–31` (numbering of `o5iso/ftypes.py`) do not occur;
type `28` is `{δ} = {5,5,4,2⁶}`, `c₂ = 188`.
-/

open Finset

namespace Plane18
namespace Order5Types

open Order5 (agree)

variable {E X : Type*} [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X]

/-! ### One row of `B` through `ℰ` -/

section rows

variable (B : X → E → ℕ) (e : E) (x : X)

lemma mem_two_iff {p q : E} {P : E → Prop} [DecidablePred P]
    (h : (univ.filter P) = {p, q}) (w : E) : P w ↔ w = p ∨ w = q := by
  have := congrArg (fun s => w ∈ s) h
  simpa using this

/-- A row with `B_{𝒳ℰ} = 2`: the other non-zero entries are `2, 1, 1`. -/
lemma row_two (hle : ∀ w, B x w ≤ 2) (h2 : (univ.filter fun w => B x w = 2).card = 2)
    (h1 : (univ.filter fun w => B x w = 1).card = 2) (hx : B x e = 2) :
    ∃ a b c : E, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ w, w ≠ e → B x w =
        (if a = w then 2 else 0) + (if b = w then 1 else 0) + (if c = w then 1 else 0) := by
  obtain ⟨p, q, hpq, hS2⟩ := card_eq_two.mp h2
  obtain ⟨b, c, hbc, hS1⟩ := card_eq_two.mp h1
  have m2 := mem_two_iff hS2
  have m1 := mem_two_iff hS1
  have hb : B x b = 1 := (m1 b).mpr (Or.inl rfl)
  have hc : B x c = 1 := (m1 c).mpr (Or.inr rfl)
  -- the other entry `2`
  obtain ⟨a, hae, ha, hm2⟩ : ∃ a, a ≠ e ∧ B x a = 2 ∧ ∀ w, B x w = 2 ↔ w = e ∨ w = a := by
    rcases (m2 e).mp hx with rfl | rfl
    · exact ⟨q, Ne.symm hpq, (m2 q).mpr (Or.inr rfl), m2⟩
    · exact ⟨p, hpq, (m2 p).mpr (Or.inl rfl), fun w => (m2 w).trans or_comm⟩
  refine ⟨a, b, c, hae, ?_, ?_, ?_, ?_, hbc, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · intro w hw
    have := hle w
    rcases (by omega : B x w = 0 ∨ B x w = 1 ∨ B x w = 2) with h | h | h
    · have n2 : a ≠ w := by rintro rfl; omega
      have n1 : b ≠ w := by rintro rfl; omega
      have n3 : c ≠ w := by rintro rfl; omega
      simp [n1, n2, n3, h]
    · rcases (m1 w).mp h with rfl | rfl
      · have n2 : a ≠ w := by rintro rfl; omega
        simp [n2, hbc.symm, h]
      · have n2 : a ≠ w := by rintro rfl; omega
        simp [n2, hbc, h]
    · rcases (hm2 w).mp h with rfl | rfl
      · exact absurd rfl hw
      · have n1 : b ≠ w := by rintro rfl; omega
        have n3 : c ≠ w := by rintro rfl; omega
        simp [n1, n3, h]

/-- A row with `B_{𝒳ℰ} = 1`: the other non-zero entries are `2, 2, 1`. -/
lemma row_one (hle : ∀ w, B x w ≤ 2) (h2 : (univ.filter fun w => B x w = 2).card = 2)
    (h1 : (univ.filter fun w => B x w = 1).card = 2) (hx : B x e = 1) :
    ∃ a b c : E, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ w, w ≠ e → B x w =
        (if a = w then 2 else 0) + (if b = w then 2 else 0) + (if c = w then 1 else 0) := by
  obtain ⟨a, b, hab, hS2⟩ := card_eq_two.mp h2
  obtain ⟨p, q, hpq, hS1⟩ := card_eq_two.mp h1
  have m2 := mem_two_iff hS2
  have m1 := mem_two_iff hS1
  have ha : B x a = 2 := (m2 a).mpr (Or.inl rfl)
  have hb : B x b = 2 := (m2 b).mpr (Or.inr rfl)
  obtain ⟨c, hce, hc, hm1⟩ : ∃ c, c ≠ e ∧ B x c = 1 ∧ ∀ w, B x w = 1 ↔ w = e ∨ w = c := by
    rcases (m1 e).mp hx with rfl | rfl
    · exact ⟨q, Ne.symm hpq, (m1 q).mpr (Or.inr rfl), m1⟩
    · exact ⟨p, hpq, (m1 p).mpr (Or.inl rfl), fun w => (m1 w).trans or_comm⟩
  refine ⟨a, b, c, ?_, ?_, hce, hab, ?_, ?_, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · intro w hw
    have := hle w
    rcases (by omega : B x w = 0 ∨ B x w = 1 ∨ B x w = 2) with h | h | h
    · have n2 : a ≠ w := by rintro rfl; omega
      have n1 : b ≠ w := by rintro rfl; omega
      have n3 : c ≠ w := by rintro rfl; omega
      simp [n1, n2, n3, h]
    · rcases (hm1 w).mp h with rfl | rfl
      · exact absurd rfl hw
      · have n1 : a ≠ w := by rintro rfl; omega
        have n2 : b ≠ w := by rintro rfl; omega
        simp [n1, n2, h]
    · rcases (m2 w).mp h with rfl | rfl
      · have n3 : c ≠ w := by rintro rfl; omega
        simp [n3, hab, Ne.symm hab, h]
      · have n3 : c ≠ w := by rintro rfl; omega
        simp [n3, hab, Ne.symm hab, h]

end rows

/-! ### The slots of a word -/

/-- The data extracted from (F3) for a word `ℰ`: its rows `Xr 0, …, Xr 3` and the words `π s` of
the `12` slots. -/
structure Slots (B : X → E → ℕ) (e : E) where
  Xr : ℕ → X
  π : ℕ → E
  Xr_inj : ∀ q < 4, ∀ q' < 4, Xr q = Xr q' → q = q'
  hBe : ∀ q < 4, B (Xr q) e = ev (3 * q)
  hsupp : ∀ x, B x e ≠ 0 → ∃ q < 4, Xr q = x
  π_ne : ∀ s < 12, π s ≠ e
  hrow : ∀ q < 4, ∀ w, w ≠ e →
    B (Xr q) w = ∑ i ∈ range 3, if π (3 * q + i) = w then role (3 * q + i) else 0
  hdist : ∀ q < 4, ∀ i < 3, ∀ j < 3, i ≠ j → π (3 * q + i) ≠ π (3 * q + j)

set_option maxHeartbeats 1000000 in
/-- Every word has its slots. -/
theorem exists_slots (B : X → E → ℕ)
    (F3_row : ∀ x, (∀ e, B x e ≤ 2) ∧ (univ.filter fun e => B x e = 2).card = 2 ∧
      (univ.filter fun e => B x e = 1).card = 2)
    (F3_col : ∀ e, (univ.filter fun x => B x e = 2).card = 2 ∧
      (univ.filter fun x => B x e = 1).card = 2) (e : E) : Nonempty (Slots B e) := by
  obtain ⟨x0, x1, h01, hS2⟩ := card_eq_two.mp (F3_col e).1
  obtain ⟨x2, x3, h23, hS1⟩ := card_eq_two.mp (F3_col e).2
  have m2 := mem_two_iff hS2
  have m1 := mem_two_iff hS1
  have hx0 : B x0 e = 2 := (m2 x0).mpr (Or.inl rfl)
  have hx1 : B x1 e = 2 := (m2 x1).mpr (Or.inr rfl)
  have hx2 : B x2 e = 1 := (m1 x2).mpr (Or.inl rfl)
  have hx3 : B x3 e = 1 := (m1 x3).mpr (Or.inr rfl)
  obtain ⟨a0, b0, c0, ha0, hb0, hc0, hab0, hac0, hbc0, hr0⟩ :=
    row_two B e x0 (F3_row x0).1 (F3_row x0).2.1 (F3_row x0).2.2 hx0
  obtain ⟨a1, b1, c1, ha1, hb1, hc1, hab1, hac1, hbc1, hr1⟩ :=
    row_two B e x1 (F3_row x1).1 (F3_row x1).2.1 (F3_row x1).2.2 hx1
  obtain ⟨a2, b2, c2, ha2, hb2, hc2, hab2, hac2, hbc2, hr2⟩ :=
    row_one B e x2 (F3_row x2).1 (F3_row x2).2.1 (F3_row x2).2.2 hx2
  obtain ⟨a3, b3, c3, ha3, hb3, hc3, hab3, hac3, hbc3, hr3⟩ :=
    row_one B e x3 (F3_row x3).1 (F3_row x3).2.1 (F3_row x3).2.2 hx3
  let Xr : ℕ → X := fun
    | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  let π : ℕ → E := fun
    | 0 => a0 | 1 => b0 | 2 => c0 | 3 => a1 | 4 => b1 | 5 => c1
    | 6 => a2 | 7 => b2 | 8 => c2 | 9 => a3 | 10 => b3 | 11 => c3 | _ => e
  have e0 : Xr 0 = x0 := rfl
  have e1 : Xr 1 = x1 := rfl
  have e2 : Xr 2 = x2 := rfl
  have e3 : Xr 3 = x3 := rfl
  have p0 : π 0 = a0 := rfl
  have p1 : π 1 = b0 := rfl
  have p2 : π 2 = c0 := rfl
  have p3 : π 3 = a1 := rfl
  have p4 : π 4 = b1 := rfl
  have p5 : π 5 = c1 := rfl
  have p6 : π 6 = a2 := rfl
  have p7 : π 7 = b2 := rfl
  have p8 : π 8 = c2 := rfl
  have p9 : π 9 = a3 := rfl
  have p10 : π 10 = b3 := rfl
  have p11 : π 11 = c3 := rfl
  clear_value Xr π
  have n02 : x0 ≠ x2 := by rintro rfl; omega
  have n03 : x0 ≠ x3 := by rintro rfl; omega
  have n12 : x1 ≠ x2 := by rintro rfl; omega
  have n13 : x1 ≠ x3 := by rintro rfl; omega
  refine ⟨⟨Xr, π, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq q' hq' h
    interval_cases q <;> interval_cases q' <;> (try simp only [e0, e1, e2, e3] at h) <;>
      (first
        | rfl
        | exact absurd h h01
        | exact absurd h.symm h01
        | exact absurd h h23
        | exact absurd h.symm h23
        | exact absurd h n02
        | exact absurd h.symm n02
        | exact absurd h n03
        | exact absurd h.symm n03
        | exact absurd h n12
        | exact absurd h.symm n12
        | exact absurd h n13
        | exact absurd h.symm n13)
  · intro q hq
    interval_cases q
    · rw [e0, hx0]; rfl
    · rw [e1, hx1]; rfl
    · rw [e2, hx2]; rfl
    · rw [e3, hx3]; rfl
  · intro x hx
    have := (F3_row x).1 e
    rcases (by omega : B x e = 1 ∨ B x e = 2) with h | h
    · rcases (m1 x).mp h with rfl | rfl
      · exact ⟨2, by norm_num, e2⟩
      · exact ⟨3, by norm_num, e3⟩
    · rcases (m2 x).mp h with rfl | rfl
      · exact ⟨0, by norm_num, e0⟩
      · exact ⟨1, by norm_num, e1⟩
  · intro s hs
    interval_cases s <;>
      simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] <;> assumption
  · intro q hq w hw
    have hrole : ∀ s, role s = if s % 3 = 0 then 2 else if s < 6 then 1 else
        if s % 3 = 1 then 2 else 1 := fun s => rfl
    interval_cases q <;>
      simp only [e0, e1, e2, e3, hr0 w hw, hr1 w hw, hr2 w hw, hr3 w hw, sum_range_succ,
        sum_range_zero, Nat.reduceMul, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10,
        p11, hrole, Nat.reduceMod, Nat.reduceLT, zero_add] <;> norm_num
  · intro q hq i hi j hj hij
    interval_cases q <;> interval_cases i <;> interval_cases j <;>
      simp only [Nat.reduceMul, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] <;>
      (first | exact absurd rfl hij | assumption | exact Ne.symm (by assumption))


/-! ### From the slots to the finite check -/

/-- `δ(ℰ,ℰ') = (BᵀB)_{ℰℰ'}`. -/
def delta (B : X → E → ℕ) (e e' : E) : ℕ := ∑ x, B x e * B x e'

namespace Slots

variable {B : X → E → ℕ} {e : E} (S : Slots B e)

lemma sum_range12 (g : ℕ → ℕ) :
    ∑ s ∈ range 12, g s = ∑ q ∈ range 4, ∑ i ∈ range 3, g (3 * q + i) := by
  simp [sum_range_succ]; ring

/-- `δ(ℰ, w) = Σ_q B_{𝒳_q ℰ} B_{𝒳_q w}`. -/
lemma delta_e (w : E) : delta B e w = ∑ q ∈ range 4, ev (3 * q) * B (S.Xr q) w := by
  have himg : ∑ x ∈ (range 4).image S.Xr, B x e * B x w = ∑ x, B x e * B x w := by
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    by_contra h
    obtain ⟨q, hq, rfl⟩ := S.hsupp x (fun h0 => h (by rw [h0, zero_mul]))
    exact hx (mem_image.mpr ⟨q, mem_range.mpr hq, rfl⟩)
  rw [delta, ← himg, sum_image fun q hq q' hq' h =>
    S.Xr_inj q (mem_range.mp hq) q' (mem_range.mp hq') h]
  refine sum_congr rfl fun q hq => ?_
  rw [S.hBe q (mem_range.mp hq)]

lemma delta_ge (w w' : E) :
    ∑ q ∈ range 4, B (S.Xr q) w * B (S.Xr q) w' ≤ delta B w w' := by
  rw [delta, ← sum_image (f := fun x => B x w * B x w') fun q hq q' hq' h =>
    S.Xr_inj q (mem_range.mp hq) q' (mem_range.mp hq') h]
  exact sum_le_sum_of_subset (subset_univ _)

lemma ev_eq {q i : ℕ} (hq : q < 4) (hi : i < 3) : ev (3 * q + i) = ev (3 * q) := by
  interval_cases q <;> interval_cases i <;> rfl

/-- `δ(ℰ, w) = Σ_{slots s with word w} con s` for `w ≠ ℰ`. -/
lemma delta_e_slots (w : E) (hw : w ≠ e) :
    delta B e w = ∑ s ∈ range 12, if S.π s = w then con s else 0 := by
  rw [S.delta_e, sum_range12]
  refine sum_congr rfl fun q hq => ?_
  rw [S.hrow q (mem_range.mp hq) w hw, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [con, ev_eq (mem_range.mp hq) (mem_range.mp hi)]
  split_ifs <;> ring

/-- The representative slot: the least slot with the same word. -/
noncomputable def rep (s : ℕ) : ℕ := if s < 12 then Nat.find (⟨s, rfl⟩ : ∃ t, S.π t = S.π s) else 0

lemma rep_spec {s : ℕ} (hs : s < 12) : S.π (S.rep s) = S.π s := by
  rw [rep, if_pos hs]; exact Nat.find_spec (⟨s, rfl⟩ : ∃ t, S.π t = S.π s)

lemma rep_le {s : ℕ} (hs : s < 12) : S.rep s ≤ s := by
  rw [rep, if_pos hs]; exact Nat.find_min' _ rfl

lemma rep_min {s t : ℕ} (hs : s < 12) (h : S.π t = S.π s) : S.rep s ≤ t := by
  rw [rep, if_pos hs]; exact Nat.find_min' _ h

lemma rep_lt {s : ℕ} (hs : s < 12) : S.rep s < 12 := lt_of_le_of_lt (S.rep_le hs) hs

lemma rep_eq_iff {s t : ℕ} (hs : s < 12) (ht : t < 12) : S.rep s = S.rep t ↔ S.π s = S.π t := by
  constructor
  · intro h; rw [← S.rep_spec hs, ← S.rep_spec ht, h]
  · intro h
    exact le_antisymm (S.rep_min hs ((S.rep_spec ht).trans h.symm))
      (S.rep_min ht ((S.rep_spec hs).trans h))

lemma rep_rep {s : ℕ} (hs : s < 12) : S.rep (S.rep s) = S.rep s :=
  (S.rep_eq_iff (S.rep_lt hs) hs).mpr (S.rep_spec hs)

lemma rep_ge {s : ℕ} (hs : 12 ≤ s) : S.rep s = 0 := by rw [rep, if_neg (by omega)]

lemma mem_blocks {b : ℕ} : b ∈ blocks S.rep ↔ b < 12 ∧ S.rep b = b := by
  simp [blocks]

/-- For a representative `b`: `r s = b ↔ π s = π b`. -/
lemma rep_eq_block {b s : ℕ} (hb : b ∈ blocks S.rep) (hs : s < 12) :
    S.rep s = b ↔ S.π s = S.π b := by
  obtain ⟨hb12, hbb⟩ := S.mem_blocks.mp hb
  conv_lhs => rw [← hbb]
  exact S.rep_eq_iff hs hb12

lemma dE_block {b : ℕ} (hb : b ∈ blocks S.rep) : dE S.rep b = delta B e (S.π b) := by
  rw [S.delta_e_slots _ (S.π_ne b (S.mem_blocks.mp hb).1), dE]
  refine sum_congr rfl fun s hs => ?_
  exact if_congr (S.rep_eq_block hb (mem_range.mp hs)) rfl rfl

lemma rowB_block {b q : ℕ} (hb : b ∈ blocks S.rep) (hq : q < 4) :
    rowB S.rep q b = B (S.Xr q) (S.π b) := by
  rw [S.hrow q hq _ (S.π_ne b (S.mem_blocks.mp hb).1), rowB]
  refine sum_congr rfl fun i hi => ?_
  exact if_congr (S.rep_eq_block hb (by simp at hi; omega)) rfl rfl

lemma Lr_le {b b' : ℕ} (hb : b ∈ blocks S.rep) (hb' : b' ∈ blocks S.rep) :
    Lr S.rep b b' ≤ delta B (S.π b) (S.π b') := by
  refine le_trans (le_of_eq ?_) (S.delta_ge _ _)
  refine sum_congr rfl fun q hq => ?_
  rw [S.rowB_block hb (mem_range.mp hq), S.rowB_block hb' (mem_range.mp hq)]

lemma injOn_blocks : Set.InjOn S.π (blocks S.rep) := by
  intro b hb b' hb' h
  have h1 := S.mem_blocks.mp hb
  have h2 := S.mem_blocks.mp hb'
  rw [← h1.2, ← h2.2]
  exact (S.rep_eq_iff h1.1 h2.1).mpr h

/-- Every word with `δ(ℰ, w) > 0` is the word of a representative. -/
lemma mem_image_of_pos {w : E} (hw : w ≠ e) (h : delta B e w ≠ 0) :
    w ∈ (blocks S.rep).image S.π := by
  rw [S.delta_e_slots w hw] at h
  obtain ⟨s, hs, hsw⟩ : ∃ s ∈ range 12, S.π s = w := by
    by_contra hn
    push_neg at hn
    exact h (sum_eq_zero fun s hs => by rw [if_neg (hn s hs)])
  have hs' := mem_range.mp hs
  exact mem_image.mpr ⟨S.rep s, S.mem_blocks.mpr ⟨S.rep_lt hs', S.rep_rep hs'⟩,
    (S.rep_spec hs').trans hsw⟩

end Slots

/-! ### The main theorem -/

section main

variable {L0 : Type*} [Fintype L0] (f : E → L0 → Fin 3) (B : X → E → ℕ)
  (hL : Fintype.card L0 = 13) (hE : Fintype.card E = 27)
  (F2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
  (F3_row : ∀ x, (∀ e, B x e ≤ 2) ∧ (univ.filter fun e => B x e = 2).card = 2 ∧
    (univ.filter fun e => B x e = 1).card = 2)
  (F3_col : ∀ e, (univ.filter fun x => B x e = 2).card = 2 ∧
    (univ.filter fun x => B x e = 1).card = 2)

/-- `c₂(ℰ) = Σ_{ℰ' ≠ ℰ} C(a(ℰ,ℰ'), 2)`. -/
def c2 (e : E) : ℕ := ∑ e' ∈ univ.erase e, (agree f e e').choose 2

include hL hE F2 F3_row F3_col in
/-- **`c₂(ℰ) ≤ 186` for every word.**  Equivalently the types `11–17, 22–26, 28–31` of (F3) do
not occur (notes `o5RF`, `o5pbmin`). -/
theorem c2_le_186 (e : E) : c2 f e ≤ 186 := by
  obtain ⟨S⟩ := exists_slots B F3_row F3_col e
  have hF2 : ∀ w w', w ≠ w' → agree f w w' + delta B w w' = 5 := F2
  -- the slot configuration passes the check
  have hchk : checkFun S.rep = true := by
    refine checkFun_of S.rep (fun i hi => S.rep_ge hi) (fun i hi => S.rep_le hi)
      (fun i hi => S.rep_rep hi) (fun i hi j hj hji h => ?_) (fun b => ?_)
    · have hq : i / 3 < 4 := by omega
      have := S.hdist (i / 3) hq (j % 3) (by omega) (i % 3) (by omega) (by omega)
      rw [show 3 * (i / 3) + j % 3 = j by omega, show 3 * (i / 3) + i % 3 = i by omega] at this
      exact this ((S.rep_eq_iff (by omega) hi).mp h)
    · by_cases hb : b ∈ blocks S.rep
      · rw [S.dE_block hb]
        have := hF2 e (S.π b) (S.π_ne b (S.mem_blocks.mp hb).1).symm
        omega
      · refine le_of_eq_of_le (sum_eq_zero fun s hs => ?_) (Nat.zero_le 5)
        have hs' := mem_range.mp hs
        rw [if_neg]
        rintro rfl
        exact hb (S.mem_blocks.mpr ⟨S.rep_lt hs', S.rep_rep hs'⟩)
  have hP : (blocks S.rep).image S.π ⊆ univ.erase e := fun w hw => by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
    exact mem_erase.mpr ⟨S.π_ne b (S.mem_blocks.mp hb).1, mem_univ _⟩
  have hagree : ∀ b ∈ blocks S.rep, agree f e (S.π b) = 5 - dE S.rep b := fun b hb => by
    rw [S.dE_block hb]
    have := hF2 e (S.π b) (S.π_ne b (S.mem_blocks.mp hb).1).symm
    omega
  simp only [checkFun, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hchk
  rcases hchk with hc | ⟨K, hK, hkill⟩
  · -- `c₂` equals `c2val`
    refine le_of_eq_of_le ?_ hc
    have hA : ∑ b ∈ blocks S.rep, (agree f e (S.π b)).choose 2 =
        ∑ b ∈ blocks S.rep, (5 - dE S.rep b).choose 2 :=
      sum_congr rfl fun b hb => by rw [hagree b hb]
    have h5 : ∀ w ∈ univ.erase e \ (blocks S.rep).image S.π, (agree f e w).choose 2 = 10 := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
      have hwe := (mem_erase.mp hw1).1
      have h0 : delta B e w = 0 := by
        by_contra h; exact hw2 (S.mem_image_of_pos hwe h)
      have := hF2 e w hwe.symm
      rw [show agree f e w = 5 by omega]; rfl
    have hcard : (univ.erase e \ (blocks S.rep).image S.π).card = 26 - (blocks S.rep).card := by
      have h1 := card_sdiff_add_card_eq_card hP
      rw [card_erase_of_mem (mem_univ e), card_univ, hE,
        card_image_of_injOn S.injOn_blocks] at h1
      omega
    have hB : ∑ w ∈ univ.erase e \ (blocks S.rep).image S.π, (agree f e w).choose 2 =
        10 * (26 - (blocks S.rep).card) := by
      rw [sum_congr rfl h5, sum_const, hcard, smul_eq_mul, mul_comm]
    have hsplit := sum_sdiff hP (f := fun w => (agree f e w).choose 2)
    rw [sum_image S.injOn_blocks] at hsplit
    rw [c2, ← hsplit, hA, hB, c2val, add_comm]
  · -- the partners `K` violate Lemma PHE
    exfalso
    set Kf := K.toFinset
    have hKsub : Kf ⊆ blocks S.rep := by
      intro b hb
      simp only [cands, List.mem_flatMap, List.mem_range, List.mem_sublistsLen] at hK
      obtain ⟨n, _, hsub, _⟩ := hK
      have := hsub.subset (List.mem_toFinset.mp hb)
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at this
      exact S.mem_blocks.mpr this
    have hinj : Set.InjOn S.π Kf := S.injOn_blocks.mono hKsub
    have hW : (Kf.image S.π).card = Kf.card := card_image_of_injOn hinj
    have hph := phe f e (Kf.image S.π)
    rw [hL, hW, sum_image hinj, sum_image hinj] at hph
    rw [sum_congr rfl fun b _ => sum_image hinj] at hph
    rw [sum_congr rfl fun b hb => hagree b (hKsub hb)] at hph
    -- the double sum of `a` over `W`
    have hpair : ∀ b ∈ Kf, ∀ b' ∈ Kf, b ≠ b' →
        agree f (S.π b) (S.π b') + Lr S.rep b b' ≤ 5 := by
      intro b hb b' hb' hne
      have hne' : S.π b ≠ S.π b' := fun h => hne (hinj hb hb' h)
      have := hF2 _ _ hne'
      have := S.Lr_le (hKsub hb) (hKsub hb')
      omega
    have hdiag : ∀ b, agree f (S.π b) (S.π b) = 13 := fun b => by simp [agree, hL]
    have hrow : ∀ b ∈ Kf, ∑ b' ∈ Kf, agree f (S.π b) (S.π b') + ∑ b' ∈ Kf.erase b, Lr S.rep b b'
        ≤ 13 + 5 * (Kf.card - 1) := by
      intro b hb
      rw [← add_sum_erase Kf _ hb, hdiag, add_assoc, ← sum_add_distrib]
      have : ∑ b' ∈ Kf.erase b, (agree f (S.π b) (S.π b') + Lr S.rep b b') ≤
          ∑ _b' ∈ Kf.erase b, 5 := sum_le_sum fun b' hb' =>
        hpair b hb b' (mem_of_mem_erase hb') (ne_of_mem_erase hb').symm
      rw [sum_const, card_erase_of_mem hb, smul_eq_mul] at this
      omega
    have htot : ∑ b ∈ Kf, ∑ b' ∈ Kf, agree f (S.π b) (S.π b') +
        ∑ b ∈ Kf, ∑ b' ∈ Kf.erase b, Lr S.rep b b' ≤ 13 * Kf.card + 5 * (Kf.card * (Kf.card - 1)) := by
      rw [← sum_add_distrib]
      refine (sum_le_sum hrow).trans (le_of_eq ?_)
      rw [sum_const, smul_eq_mul]; ring
    have hQT : (QT.getD Kf.card []).getD (∑ b ∈ Kf, (5 - dE S.rep b)) 0 ≤
        (Qrow Kf.card 13).getD (∑ b ∈ Kf, (5 - dE S.rep b)) 0 := by
      rcases Nat.lt_or_ge Kf.card 13 with h | h
      · simp [QT, List.getD_eq_getElem?_getD, h]
      · simp [QT, List.getD_eq_getElem?_getD, h]
    simp only [kills, decide_eq_true_eq] at hkill
    omega

include hL hE F2 F3_row F3_col in
/-- At most `18` words agree with `ℰ` in `5` coordinates (`c₅ ≤ 18`), i.e. every word has at least
`8` partners with `δ > 0`. -/
theorem c5_le_18 (e : E) : ((univ.erase e).filter fun e' => agree f e e' = 5).card ≤ 18 := by
  have h := c2_le_186 f B hL hE F2 F3_row F3_col e
  have : 10 * ((univ.erase e).filter fun e' => agree f e e' = 5).card ≤ c2 f e := by
    have h1 : ∑ e' ∈ (univ.erase e).filter (fun e' => agree f e e' = 5), (agree f e e').choose 2
        = 10 * ((univ.erase e).filter fun e' => agree f e e' = 5).card := by
      rw [sum_congr rfl fun e' he' => by rw [(mem_filter.mp he').2], sum_const, smul_eq_mul,
        mul_comm]; rfl
    rw [← h1, c2]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  omega

end main

end Order5Types

namespace Order5
namespace O5Data

open Order5Types

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  [DecidableEq E] [DecidableEq X]

/-- `c₂(ℰ) ≤ 186` for the configuration `O5Data` (`|E| = 27` from (F1)). -/
theorem c2_le_186 (D : O5Data P0 L0 E X) (e : E) : Order5Types.c2 D.f e ≤ 186 := by
  have hL : Fintype.card L0 = 13 := by rw [D.pi0.card_lines]; norm_num
  obtain ⟨L⟩ : Nonempty L0 := by
    rw [← Fintype.card_pos_iff, hL]; norm_num
  have hE : Fintype.card E = 27 := by
    have h := Order5.sum_fiber_card (fun e => D.f e L) univ
    simp only [Fin.sum_univ_three, D.F1] at h
    rw [← card_univ]; omega
  exact Order5Types.c2_le_186 D.f D.B hL hE D.F2 D.F3_row D.F3_col e

end O5Data
end Order5
end Plane18
