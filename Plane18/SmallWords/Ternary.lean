import Plane18.SmallWords.OddSet

/-!
# Ternary words: Lemma `excess` and Proposition `w29` of `small-words.tex`

A word `w ∈ 𝔽₃^P` with entries in `{0, ±1}` is described by `A = {w = 1}` and `B = {w = -1}`.
It lies in `C₃^⊥` (orthogonal to every line) iff every line `ℓ` has `|ℓ ∩ A| ≡ |ℓ ∩ B| (mod 3)`
(`IsTernaryDual`; `inDual_iff` connects this to `w : P → ZMod 3`).

* `excess`: Lemma `excess` (for `n = 18`).
* `no_weight_29`: Proposition `w29`: for `n = 18`, `C₃^⊥` has no word of weight `29`.
-/

namespace Plane18

lemma zmod3_cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
lemma zmod3_01 : (0 : ZMod 3) ≠ 1 := by decide
lemma zmod3_02 : (0 : ZMod 3) ≠ 2 := by decide
lemma zmod3_12 : (1 : ZMod 3) ≠ 2 := by decide
lemma zmod3_3 : (3 : ZMod 3) = 0 := by decide

end Plane18

open Finset
open scoped Classical

namespace Plane18

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L]

section Generic

variable {n : ℕ} (pl : ProjectivePlane P L n)

lemma pencil_sum_int (T : Finset P) (x : P) :
    ∑ ℓ ∈ pl.pencil x, (pl.meet T ℓ : ℤ) = T.card + if x ∈ T then (n : ℤ) else 0 := by
  have h : ∑ ℓ ∈ pl.pencil x, pl.meet T ℓ = _ := pl.sum_meet_pencil T x
  rw [← Nat.cast_sum, h]
  split_ifs <;> simp

lemma mem_pencil {x : P} {ℓ : L} : ℓ ∈ pl.pencil x ↔ pl.inc x ℓ := by simp

lemma one_le_meet {T : Finset P} {x : P} {ℓ : L} (hx : x ∈ T) (hxl : pl.inc x ℓ) :
    1 ≤ pl.meet T ℓ :=
  Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxl⟩⟩

lemma exists_mem_of_one_le_meet {T : Finset P} {ℓ : L} (h : 1 ≤ pl.meet T ℓ) :
    ∃ x ∈ T, pl.inc x ℓ := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

lemma meet_le_card (T : Finset P) (ℓ : L) : pl.meet T ℓ ≤ T.card := Finset.card_filter_le _ _

/-- Two distinct lines share at most one point of `B`. -/
lemma card_two_lines_le_one (B : Finset P) {m m' : L} (h : m ≠ m') :
    (B.filter fun Q => pl.inc Q m ∧ pl.inc Q m').card ≤ 1 :=
  (Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ B))).trans
    (by rw [pl.card_points_on, if_neg h])

/-- A line `ℓ ≠ m` meets `B ∩ m` in at most one point. -/
lemma meet_filter_le_one (B : Finset P) {m ℓ : L} (h : m ≠ ℓ) :
    pl.meet (B.filter fun Q => pl.inc Q m) ℓ ≤ 1 := by
  unfold meet; rw [Finset.filter_filter]; exact pl.card_two_lines_le_one B h

lemma meet_add_one_le {Y B : Finset P} (hYB : Y ⊆ B) {x : P} (hx : x ∈ B) (hxY : x ∉ Y)
    {ℓ : L} (hxl : pl.inc x ℓ) : pl.meet Y ℓ + 1 ≤ pl.meet B ℓ := by
  unfold meet
  have hsub : insert x (Y.filter fun z => pl.inc z ℓ) ⊆ B.filter fun z => pl.inc z ℓ := by
    intro z hz
    rw [mem_insert] at hz
    rcases hz with rfl | hz
    · exact mem_filter.mpr ⟨hx, hxl⟩
    · exact mem_filter.mpr ⟨hYB (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (fun h => hxY (mem_filter.mp h).1)] at this

/-- Double count `∑_ℓ |ℓ ∩ T| f(ℓ) = ∑_{x ∈ T} ∑_{ℓ ∋ x} f(ℓ)`. -/
lemma sum_meet_mul (T : Finset P) (f : L → ℤ) :
    ∑ ℓ, (pl.meet T ℓ : ℤ) * f ℓ = ∑ x ∈ T, ∑ ℓ ∈ pl.pencil x, f ℓ := by
  simp_rw [pl.meet_eq_sum]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs <;> simp

/-- `∑_{Q ∈ B} #{ℓ ∋ Q : p ℓ} = ∑_{p ℓ} |ℓ ∩ B|`. -/
lemma sum_card_pencil_filter (B : Finset P) (p : L → Prop) [DecidablePred p] :
    ∑ Q ∈ B, ((pl.pencil Q).filter p).card = ∑ m ∈ univ.filter p, pl.meet B m := by
  have e1 : ∀ Q, ((pl.pencil Q).filter p).card = ∑ ℓ, if pl.inc Q ℓ ∧ p ℓ then 1 else 0 := by
    intro Q; rw [Finset.filter_filter, Finset.card_filter]
  rw [Finset.sum_congr rfl fun Q _ => e1 Q, Finset.sum_filter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases hp : p ℓ
  · simp [hp, pl.meet_eq_sum]
  · simp [hp]

/-- `∑_{Q ∈ B} #{ℓ ∋ Q : p ℓ}² = ∑_{p m} ∑_{p m'} |B ∩ m ∩ m'|`. -/
lemma sum_card_pencil_filter_sq (B : Finset P) (p : L → Prop) [DecidablePred p] :
    ∑ Q ∈ B, ((pl.pencil Q).filter p).card ^ 2
      = ∑ m ∈ univ.filter p, ∑ m' ∈ univ.filter p,
          (B.filter fun Q => pl.inc Q m ∧ pl.inc Q m').card := by
  have e : ∀ Q, ((pl.pencil Q).filter p).card
      = ∑ m ∈ univ.filter p, if pl.inc Q m then 1 else 0 := by
    intro Q
    rw [← Finset.card_filter, Finset.filter_filter, Finset.filter_filter]
    congr 1; ext m; simp [and_comm]
  simp_rw [e, sq, Finset.sum_mul_sum, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases a : pl.inc Q m <;> by_cases b : pl.inc Q m' <;> simp [a, b]

lemma sum_ind {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (c : ℤ) :
    ∑ i ∈ s, (if p i then c else 0) = c * (s.filter p).card := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Generic

/-! ### Words of `C₃^⊥` -/

/-- The word with `+1` on `A` and `-1` on `B` lies in `C₃^⊥`: `A`, `B` are disjoint and every
line meets them in congruent numbers of points mod `3`. -/
def IsTernaryDual {n : ℕ} (pl : ProjectivePlane P L n) (A B : Finset P) : Prop :=
  Disjoint A B ∧ ∀ ℓ, pl.meet A ℓ % 3 = pl.meet B ℓ % 3

lemma IsTernaryDual.symm {n : ℕ} {pl : ProjectivePlane P L n} {A B : Finset P}
    (hw : IsTernaryDual pl A B) : IsTernaryDual pl B A :=
  ⟨hw.1.symm, fun ℓ => (hw.2 ℓ).symm⟩

/-- `ε(ℓ) = |ℓ ∩ A| + 2|ℓ ∩ B| - 3` (`ε₊`; `ε₋` is `eps pl B A`). -/
noncomputable def eps {n : ℕ} (pl : ProjectivePlane P L n) (A B : Finset P) (ℓ : L) : ℤ :=
  (pl.meet A ℓ : ℤ) + 2 * pl.meet B ℓ - 3

/-- Membership in `C₃^⊥` for `w : P → ZMod 3`. -/
def InDual3 {n : ℕ} (pl : ProjectivePlane P L n) (w : P → ZMod 3) : Prop :=
  ∀ ℓ : L, ∑ x ∈ univ.filter (fun x => pl.inc x ℓ), w x = 0

/-- The weight of `w`. -/
noncomputable def weight3 (w : P → ZMod 3) : ℕ := (univ.filter fun x => w x ≠ 0).card

section Dual
variable {n : ℕ} (pl : ProjectivePlane P L n)

lemma inDual_iff (w : P → ZMod 3) :
    InDual3 pl w ↔ IsTernaryDual pl (univ.filter fun x => w x = 1) (univ.filter fun x => w x = 2) := by
  have key : ∀ ℓ : L, ∑ x ∈ univ.filter (fun x => pl.inc x ℓ), w x
      = ((pl.meet (univ.filter fun x => w x = 1) ℓ : ℕ) : ZMod 3)
        + 2 * ((pl.meet (univ.filter fun x => w x = 2) ℓ : ℕ) : ZMod 3) := by
    intro ℓ
    simp only [meet, Finset.filter_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : pl.inc x ℓ
    · rcases zmod3_cases (w x) with ha | ha | ha <;>
        simp [h, ha, zmod3_01, zmod3_02, zmod3_12, zmod3_01.symm, zmod3_02.symm, zmod3_12.symm]
    · simp [h]
  have hdisj : Disjoint (univ.filter fun x => w x = 1) (univ.filter fun x => w x = 2) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact zmod3_12 h2
  constructor
  · intro h
    refine ⟨hdisj, fun ℓ => ?_⟩
    have := h ℓ
    rw [key] at this
    have e : ((pl.meet (univ.filter fun x => w x = 1) ℓ : ℕ) : ZMod 3)
        = ((pl.meet (univ.filter fun x => w x = 2) ℓ : ℕ) : ZMod 3) := by
      linear_combination this - ((pl.meet (univ.filter fun x => w x = 2) ℓ : ℕ) : ZMod 3) * zmod3_3
    exact (ZMod.natCast_eq_natCast_iff' _ _ 3).mp e
  · rintro ⟨-, h⟩ ℓ
    rw [key]
    have e : ((pl.meet (univ.filter fun x => w x = 1) ℓ : ℕ) : ZMod 3)
        = ((pl.meet (univ.filter fun x => w x = 2) ℓ : ℕ) : ZMod 3) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr (h ℓ)
    linear_combination e + ((pl.meet (univ.filter fun x => w x = 2) ℓ : ℕ) : ZMod 3) * zmod3_3

lemma weight3_eq (w : P → ZMod 3) :
    weight3 w = (univ.filter fun x => w x = 1).card + (univ.filter fun x => w x = 2).card := by
  rw [weight3, ← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_union]
    rcases zmod3_cases (w x) with ha | ha | ha <;>
      simp [ha, zmod3_01, zmod3_02, zmod3_12, zmod3_01.symm, zmod3_02.symm, zmod3_12.symm]
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact zmod3_12 h2

end Dual

section Eighteen

variable {pl : ProjectivePlane P L 18} {A B : Finset P}

/-- Lemma `excess`, pencil identity: for `P ∈ A`, `∑_{ℓ ∋ P} ε₊(ℓ) = a + 2b - 39`. -/
lemma pencil_eps (hw : IsTernaryDual pl A B) {x : P} (hx : x ∈ A) :
    ∑ ℓ ∈ pl.pencil x, eps pl A B ℓ = (A.card : ℤ) + 2 * B.card - 39 := by
  have h1 := pl.pencil_sum_int A x
  have h2 := pl.pencil_sum_int B x
  rw [if_pos hx] at h1
  rw [if_neg (Finset.disjoint_left.mp hw.1 hx)] at h2
  simp only [eps, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, pl.card_pencil, h1, h2]
  push_cast; ring

/-- Lemma `excess`, values: on a line meeting `A`, `ε₊ ≥ 0` and `3 ∣ ε₊`; `ε₊ = 0` exactly for
types `(1,1), (3,0)` and `ε₊ = 3` exactly for `(2,2), (4,1), (6,0)`. -/
lemma eps_values (hw : IsTernaryDual pl A B) {ℓ : L} (hu : 1 ≤ pl.meet A ℓ) :
    0 ≤ eps pl A B ℓ ∧ (3 : ℤ) ∣ eps pl A B ℓ ∧
    (eps pl A B ℓ = 0 ↔ (pl.meet A ℓ = 1 ∧ pl.meet B ℓ = 1) ∨ (pl.meet A ℓ = 3 ∧ pl.meet B ℓ = 0)) ∧
    (eps pl A B ℓ = 3 ↔ (pl.meet A ℓ = 2 ∧ pl.meet B ℓ = 2) ∨
      (pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1) ∨ (pl.meet A ℓ = 6 ∧ pl.meet B ℓ = 0)) := by
  have hc := hw.2 ℓ
  simp only [eps]
  refine ⟨by omega, ?_, by omega, by omega⟩
  exact ⟨((pl.meet A ℓ : ℤ) + 2 * pl.meet B ℓ - 3) / 3, by omega⟩

/-- Lemma `excess`, global identity `(*)`: `∑_ℓ u(ℓ) ε₊(ℓ) = a (a + 2b - 39)`. -/
lemma sum_u_eps (hw : IsTernaryDual pl A B) :
    ∑ ℓ, (pl.meet A ℓ : ℤ) * eps pl A B ℓ = A.card * ((A.card : ℤ) + 2 * B.card - 39) := by
  rw [pl.sum_meet_mul, Finset.sum_congr rfl fun x hx => pencil_eps hw hx, Finset.sum_const,
    nsmul_eq_mul]

/-- **Lemma `excess`** (both signs; `ε₋ = eps pl B A`). -/
theorem excess (hw : IsTernaryDual pl A B) :
    (∀ x ∈ A, ∑ ℓ ∈ pl.pencil x, eps pl A B ℓ = (A.card : ℤ) + 2 * B.card - 39) ∧
    (∀ y ∈ B, ∑ ℓ ∈ pl.pencil y, eps pl B A ℓ = 2 * (A.card : ℤ) + B.card - 39) ∧
    (∀ ℓ, 1 ≤ pl.meet A ℓ → 0 ≤ eps pl A B ℓ ∧ (3 : ℤ) ∣ eps pl A B ℓ ∧
      (eps pl A B ℓ = 0 ↔ (pl.meet A ℓ = 1 ∧ pl.meet B ℓ = 1) ∨
        (pl.meet A ℓ = 3 ∧ pl.meet B ℓ = 0)) ∧
      (eps pl A B ℓ = 3 ↔ (pl.meet A ℓ = 2 ∧ pl.meet B ℓ = 2) ∨
        (pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1) ∨ (pl.meet A ℓ = 6 ∧ pl.meet B ℓ = 0))) ∧
    ∑ ℓ, (pl.meet A ℓ : ℤ) * eps pl A B ℓ = A.card * ((A.card : ℤ) + 2 * B.card - 39) ∧
    ∑ ℓ, (pl.meet B ℓ : ℤ) * eps pl B A ℓ = B.card * (2 * (A.card : ℤ) + B.card - 39) := by
  refine ⟨fun x hx => pencil_eps hw hx, fun y hy => ?_, fun ℓ hu => eps_values hw hu,
    sum_u_eps hw, ?_⟩
  · rw [pencil_eps hw.symm hy]; ring
  · rw [sum_u_eps hw.symm]; ring

lemma eps_nonneg_of_mem (hw : IsTernaryDual pl A B) {x : P} (hx : x ∈ A) {ℓ : L}
    (hxl : pl.inc x ℓ) : 0 ≤ eps pl A B ℓ :=
  (eps_values hw (pl.one_le_meet hx hxl)).1

lemma eps_le_of_mem (hw : IsTernaryDual pl A B) {x : P} (hx : x ∈ A) {ℓ : L}
    (hxl : pl.inc x ℓ) : eps pl A B ℓ ≤ (A.card : ℤ) + 2 * B.card - 39 := by
  rw [← pencil_eps hw hx]
  exact Finset.single_le_sum (f := eps pl A B)
    (fun m hm => eps_nonneg_of_mem hw hx ((pl.mem_pencil).mp hm)) ((pl.mem_pencil).mpr hxl)

lemma le_of_mem (hw : IsTernaryDual pl A B) {x : P} (hx : x ∈ A) :
    39 ≤ A.card + 2 * B.card := by
  have h := pencil_eps hw hx
  have : 0 ≤ ∑ ℓ ∈ pl.pencil x, eps pl A B ℓ :=
    Finset.sum_nonneg fun m hm => eps_nonneg_of_mem hw hx ((pl.mem_pencil).mp hm)
  omega

/-! #### The case `(a, b) = (19, 10)` -/

lemma no_19_10 (hw : IsTernaryDual pl A B) (ha : A.card = 19) (hb : B.card = 10) : False := by
  obtain ⟨Q, hQ⟩ : B.Nonempty := by rw [← Finset.card_pos]; omega
  have hQA : Q ∉ A := Finset.disjoint_right.mp hw.1 hQ
  have hpt : ∀ ℓ ∈ pl.pencil Q, (pl.meet B ℓ : ℤ) - 1 ≤ 19 * (1 - pl.meet A ℓ) := by
    intro ℓ hℓ
    rw [pl.mem_pencil] at hℓ
    have hv := pl.one_le_meet hQ hℓ
    have hvb := pl.meet_le_card B ℓ
    have hc := hw.2 ℓ
    by_cases hu : 1 ≤ pl.meet A ℓ
    · obtain ⟨x, hx, hxl⟩ := pl.exists_mem_of_one_le_meet hu
      have h1 := eps_le_of_mem hw hx hxl
      have h2 := eps_nonneg_of_mem hw hx hxl
      rw [ha, hb] at h1
      simp only [eps] at h1 h2
      omega
    · omega
  have hs := Finset.sum_le_sum hpt
  have hA := pl.pencil_sum_int A Q
  have hB := pl.pencil_sum_int B Q
  rw [if_neg hQA, ha] at hA
  rw [if_pos hQ, hb] at hB
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, pl.card_pencil, hA, hB,
    nsmul_eq_mul] at hs
  push_cast at hs
  all_goals omega

/-! #### The case `(a, b) = (16, 13)` -/

section Case1613

variable (hw : IsTernaryDual pl A B) (ha : A.card = 16) (hb : B.card = 13)
include hw ha hb

lemma typeA {ℓ : L} (hu : 1 ≤ pl.meet A ℓ) :
    (pl.meet A ℓ = 1 ∧ pl.meet B ℓ = 1) ∨ (pl.meet A ℓ = 3 ∧ pl.meet B ℓ = 0) ∨
    (pl.meet A ℓ = 2 ∧ pl.meet B ℓ = 2) ∨ (pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1) ∨
    (pl.meet A ℓ = 6 ∧ pl.meet B ℓ = 0) := by
  obtain ⟨x, hx, hxl⟩ := pl.exists_mem_of_one_le_meet hu
  have h1 := eps_le_of_mem hw hx hxl
  rw [ha, hb] at h1
  have hc := hw.2 ℓ
  simp only [eps] at h1
  omega

lemma typeB {ℓ : L} (hv : 1 ≤ pl.meet B ℓ) :
    (pl.meet A ℓ = 1 ∧ pl.meet B ℓ = 1) ∨ (pl.meet A ℓ = 2 ∧ pl.meet B ℓ = 2) ∨
    (pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1) ∨
    (pl.meet A ℓ = 0 ∧ (pl.meet B ℓ = 3 ∨ pl.meet B ℓ = 6 ∨ pl.meet B ℓ = 9)) := by
  obtain ⟨y, hy, hyl⟩ := pl.exists_mem_of_one_le_meet hv
  have h1 := eps_le_of_mem hw.symm hy hyl
  rw [ha, hb] at h1
  have hc := hw.2 ℓ
  simp only [eps] at h1
  by_cases hu : 1 ≤ pl.meet A ℓ
  · rcases typeA hw ha hb hu with h | h | h | h | h <;> omega
  · omega

lemma pencil_eps_A {x : P} (hx : x ∈ A) : ∑ ℓ ∈ pl.pencil x, eps pl A B ℓ = 3 := by
  rw [pencil_eps hw hx, ha, hb]; norm_num

lemma pencil_eps_B {y : P} (hy : y ∈ B) : ∑ ℓ ∈ pl.pencil y, eps pl B A ℓ = 6 := by
  rw [pencil_eps hw.symm hy, ha, hb]; norm_num

/-- The number of lines of type `(x, y)`. -/
noncomputable abbrev nT (pl : ProjectivePlane P L 18) (A B : Finset P) (x y : ℕ) : ℕ :=
  (univ.filter fun ℓ => pl.meet A ℓ = x ∧ pl.meet B ℓ = y).card

omit hw ha hb in
lemma sum_ind_univ (x y : ℕ) (c : ℤ) :
    ∑ ℓ : L, (if pl.meet A ℓ = x ∧ pl.meet B ℓ = y then c else 0) = c * nT pl A B x y :=
  sum_ind _ _ _

/-- `n₂₂ + 2 n₄₁ + 3 n₆₀ = 8`. -/
lemma count_A : nT pl A B 2 2 + 2 * nT pl A B 4 1 + 3 * nT pl A B 6 0 = 8 := by
  have h := sum_u_eps hw
  rw [ha, hb] at h
  have e : ∀ ℓ, (pl.meet A ℓ : ℤ) * eps pl A B ℓ
      = (if pl.meet A ℓ = 2 ∧ pl.meet B ℓ = 2 then 6 else 0)
        + (if pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1 then 12 else 0)
        + (if pl.meet A ℓ = 6 ∧ pl.meet B ℓ = 0 then 18 else 0) := by
    intro ℓ
    by_cases hu : 1 ≤ pl.meet A ℓ
    · rcases typeA hw ha hb hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [eps, h1, h2]
    · have h0 : pl.meet A ℓ = 0 := by omega
      simp [h0]
  simp only [e, Finset.sum_add_distrib, sum_ind_univ] at h
  push_cast at h
  all_goals omega

/-- `n₂₂ + n₄₁ + 3 n₀₆ + 9 n₀₉ = 13`. -/
lemma count_B :
    nT pl A B 2 2 + nT pl A B 4 1 + 3 * nT pl A B 0 6 + 9 * nT pl A B 0 9 = 13 := by
  have h := sum_u_eps hw.symm
  rw [ha, hb] at h
  have e : ∀ ℓ, (pl.meet B ℓ : ℤ) * eps pl B A ℓ
      = (if pl.meet A ℓ = 2 ∧ pl.meet B ℓ = 2 then 6 else 0)
        + (if pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1 then 6 else 0)
        + (if pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6 then 18 else 0)
        + (if pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 9 then 54 else 0) := by
    intro ℓ
    by_cases hv : 1 ≤ pl.meet B ℓ
    · rcases typeB hw ha hb hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2 | h2⟩ <;>
        simp [eps, h1, h2]
    · have h0 : pl.meet B ℓ = 0 := by omega
      simp [h0]
  simp only [e, Finset.sum_add_distrib, sum_ind_univ] at h
  push_cast at h
  all_goals omega

/-- There is no line of type `(0, 9)`. -/
lemma no_0_9 (m : L) (hm : pl.meet A m = 0 ∧ pl.meet B m = 9) : False := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := B) (p := fun Q => pl.inc Q m)
  have h9 : (B.filter fun Q => pl.inc Q m).card = 9 := hm.2
  obtain ⟨R, hR⟩ : (B.filter fun Q => ¬ pl.inc Q m).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [mem_filter] at hR
  have hRY : R ∉ B.filter fun Q => pl.inc Q m := fun h => hR.2 (mem_filter.mp h).2
  have hY := pl.pencil_sum_int (B.filter fun Q => pl.inc Q m) R
  rw [if_neg hRY, h9] at hY
  have hε := pencil_eps_B hw ha hb hR.1
  have hv := pl.pencil_sum_int B R
  rw [if_pos hR.1, hb] at hv
  have hpt : ∀ ℓ ∈ pl.pencil R, 6 * (pl.meet (B.filter fun Q => pl.inc Q m) ℓ : ℤ)
      ≤ 3 * ((pl.meet B ℓ : ℤ) - 1) + eps pl B A ℓ := by
    intro ℓ hℓ
    rw [pl.mem_pencil] at hℓ
    have hne : m ≠ ℓ := by rintro rfl; exact hR.2 hℓ
    have h1 := pl.meet_filter_le_one B hne
    have h2 := pl.meet_add_one_le (Finset.filter_subset _ B) hR.1 hRY hℓ
    have h3 := eps_nonneg_of_mem hw.symm hR.1 hℓ
    have hc := hw.2 ℓ
    simp only [eps] at h3 ⊢
    omega
  have hs := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    pl.card_pencil, nsmul_eq_mul, hY, hε, hv] at hs
  push_cast at hs
  all_goals omega

/-- At most one line of type `(6, 0)`. -/
lemma unique_6_0 (l₁ l₂ : L) (h₁ : pl.meet A l₁ = 6 ∧ pl.meet B l₁ = 0)
    (h₂ : pl.meet A l₂ = 6 ∧ pl.meet B l₂ = 0) : l₁ = l₂ := by
  by_contra hne
  have eps3 : ∀ l, pl.meet A l = 6 ∧ pl.meet B l = 0 → eps pl A B l = 3 := by
    intro l h; simp [eps, h.1, h.2]
  -- no point of `A` lies on both
  have hZ : (A.filter fun Q => pl.inc Q l₂ ∧ pl.inc Q l₁) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Z hZ
    rw [mem_filter] at hZ
    have hsub : ({l₁, l₂} : Finset L) ⊆ pl.pencil Z := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact (pl.mem_pencil).mpr hZ.2.2
      · exact (pl.mem_pencil).mpr hZ.2.1
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => eps_nonneg_of_mem hw hZ.1 ((pl.mem_pencil).mp hk))
    rw [Finset.sum_pair hne, eps3 _ h₁, eps3 _ h₂, pencil_eps_A hw ha hb hZ.1] at this
    norm_num at this
  -- a point `P ∈ A ∩ l₁` off `l₂`
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := A.filter fun Q => pl.inc Q l₁) (p := fun Q => pl.inc Q l₂)
  have h6 : (A.filter fun Q => pl.inc Q l₁).card = 6 := h₁.1
  have h0 : ((A.filter fun Q => pl.inc Q l₁).filter fun Q => pl.inc Q l₂).card = 0 := by
    rw [Finset.filter_filter]
    have : (A.filter fun Q => pl.inc Q l₁ ∧ pl.inc Q l₂)
        = (A.filter fun Q => pl.inc Q l₂ ∧ pl.inc Q l₁) := by
      congr 1; ext; exact and_comm
    rw [this, hZ]; rfl
  obtain ⟨x, hx⟩ : ((A.filter fun Q => pl.inc Q l₁).filter fun Q => ¬ pl.inc Q l₂).Nonempty := by
    rw [← Finset.card_pos]; omega
  simp only [mem_filter] at hx
  obtain ⟨⟨hxA, hx1⟩, hx2⟩ := hx
  have hl1 : l₁ ∈ pl.pencil x := (pl.mem_pencil).mpr hx1
  -- all other lines through `x` have `ε₊ = 0`
  have hrest : ∑ ℓ ∈ (pl.pencil x).erase l₁, eps pl A B ℓ = 0 := by
    have := pencil_eps_A hw ha hb hxA
    rw [← Finset.add_sum_erase _ _ hl1, eps3 _ h₁] at this
    linarith
  have hzero : ∀ ℓ ∈ (pl.pencil x).erase l₁, eps pl A B ℓ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
      eps_nonneg_of_mem hw hxA ((pl.mem_pencil).mp (Finset.mem_of_mem_erase hk))).mp hrest
  set Y := A.filter fun Q => pl.inc Q l₂ with hYdef
  have hxY : x ∉ Y := fun h => hx2 (mem_filter.mp h).2
  have hYs := pl.pencil_sum_int Y x
  rw [if_neg hxY, show Y.card = 6 from h₂.1] at hYs
  have hYl1 : pl.meet Y l₁ = 0 := by
    unfold meet; rw [hYdef, Finset.filter_filter, hZ]; rfl
  have hAs := pl.pencil_sum_int A x
  rw [if_pos hxA, ha] at hAs
  rw [← Finset.add_sum_erase _ _ hl1, hYl1] at hYs
  rw [← Finset.add_sum_erase _ _ hl1, h₁.1] at hAs
  have hpt : ∀ ℓ ∈ (pl.pencil x).erase l₁, 2 * (pl.meet Y ℓ : ℤ) ≤ (pl.meet A ℓ : ℤ) - 1 := by
    intro ℓ hℓ
    have hxl := (pl.mem_pencil).mp (Finset.mem_of_mem_erase hℓ)
    have he := hzero ℓ hℓ
    have hne : l₂ ≠ ℓ := by rintro rfl; exact hx2 hxl
    have h1 := pl.meet_filter_le_one A hne
    rw [← hYdef] at h1
    have h2 := pl.meet_add_one_le (Finset.filter_subset _ A) hxA hxY hxl
    rw [← hYdef] at h2
    have hu := pl.one_le_meet hxA hxl
    simp only [eps] at he
    omega
  have hs := Finset.sum_le_sum hpt
  have hcard : ((pl.pencil x).erase l₁).card = 18 := by
    rw [Finset.card_erase_of_mem hl1, pl.card_pencil]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hcard,
    nsmul_eq_mul] at hs
  push_cast at hs hYs hAs
  linarith

lemma nT_6_0_le_one : nT pl A B 6 0 ≤ 1 := by
  rw [Finset.card_le_one]
  intro l₁ h₁ l₂ h₂
  simp only [mem_filter, mem_univ, true_and] at h₁ h₂
  exact unique_6_0 hw ha hb l₁ l₂ h₁ h₂

/-- Per line through `Q ∈ B`: `ε₋ ≥ 3·[type (0,6)] + 6·[type (4,1)]`. -/
lemma eps_B_ge {Q : P} (hQ : Q ∈ B) {ℓ : L} (hℓ : pl.inc Q ℓ) :
    (if pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6 then (3 : ℤ) else 0)
      + (if pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1 then (6 : ℤ) else 0) ≤ eps pl B A ℓ := by
  have hv := pl.one_le_meet hQ hℓ
  rcases typeB hw ha hb hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2 | h2⟩ <;>
    simp [eps, h1, h2]

/-- Three lines of type `(0,6)` are impossible (given a line of type `(4,1)`). -/
lemma not_three_0_6 (h3 : nT pl A B 0 6 = 3) (h41 : 1 ≤ nT pl A B 4 1) : False := by
  -- per point: `3k + 6t ≤ 6`, hence `3k + 2t ≤ 2 + k²`
  have hpt : ∀ Q ∈ B,
      3 * ((pl.pencil Q).filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6).card
        + 2 * ((pl.pencil Q).filter fun ℓ => pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1).card
      ≤ 2 + ((pl.pencil Q).filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6).card ^ 2 := by
    intro Q hQ
    have hs := Finset.sum_le_sum fun ℓ hℓ => eps_B_ge hw ha hb hQ ((pl.mem_pencil).mp hℓ)
    rw [Finset.sum_add_distrib, sum_ind, sum_ind, pencil_eps_B hw ha hb hQ] at hs
    generalize ((pl.pencil Q).filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6).card = k at hs ⊢
    generalize ((pl.pencil Q).filter fun ℓ => pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1).card = t at hs ⊢
    have hs' : 3 * k + 6 * t ≤ 6 := by
      have : ((3 * k + 6 * t : ℕ) : ℤ) ≤ 6 := by push_cast; linarith
      exact_mod_cast this
    have hk : k ≤ 2 := by omega
    have ht : t ≤ 1 := by omega
    interval_cases k <;> interval_cases t <;> omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, hb, smul_eq_mul, pl.sum_card_pencil_filter, pl.sum_card_pencil_filter,
    pl.sum_card_pencil_filter_sq] at hsum
  -- `∑_{(0,6)} |ℓ ∩ B| = 6 n₀₆`, `∑_{(4,1)} |ℓ ∩ B| = n₄₁`
  have e06 : ∑ m ∈ univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6), pl.meet B m
      = 6 * nT pl A B 0 6 := by
    rw [Finset.sum_congr rfl fun m hm => (mem_filter.mp hm).2.2, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have e41 : ∑ m ∈ univ.filter (fun ℓ => pl.meet A ℓ = 4 ∧ pl.meet B ℓ = 1), pl.meet B m
      = nT pl A B 4 1 := by
    rw [Finset.sum_congr rfl fun m hm => (mem_filter.mp hm).2.2, Finset.sum_const, smul_eq_mul,
      mul_one]
  -- `∑∑ |B ∩ m ∩ m'| ≤ n₀₆ (6 + n₀₆ - 1)`
  have esq : ∑ m ∈ univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6),
      ∑ m' ∈ univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6),
      (B.filter fun Q => pl.inc Q m ∧ pl.inc Q m').card ≤ nT pl A B 0 6 * (6 + 2) := by
    have : ∀ m ∈ univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6),
        ∑ m' ∈ univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6),
        (B.filter fun Q => pl.inc Q m ∧ pl.inc Q m').card ≤ 6 + 2 := by
      intro m hm
      rw [← Finset.add_sum_erase _ _ hm]
      have hself : (B.filter fun Q => pl.inc Q m ∧ pl.inc Q m).card = 6 := by
        simp only [and_self]; exact (mem_filter.mp hm).2.2
      have hrest : ∑ m' ∈ (univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6)).erase m,
          (B.filter fun Q => pl.inc Q m ∧ pl.inc Q m').card
          ≤ ((univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6)).erase m).card := by
        have := Finset.sum_le_card_nsmul
          ((univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6)).erase m)
          (fun m' => (B.filter fun Q => pl.inc Q m ∧ pl.inc Q m').card) 1
          (fun m' hm' => pl.card_two_lines_le_one B (Ne.symm (Finset.ne_of_mem_erase hm')))
        simpa using this
      rw [Finset.card_erase_of_mem hm] at hrest
      have : (univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6)).card = 3 := h3
      omega
    calc _ ≤ ∑ m ∈ univ.filter (fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6), (6 + 2) :=
          Finset.sum_le_sum this
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [e06, e41, h3] at hsum
  rw [h3] at esq
  omega

/-- Two lines of type `(0,6)` are impossible. -/
lemma not_two_0_6 (h2 : nT pl A B 0 6 = 2) : False := by
  obtain ⟨m₁, m₂, hne, hM⟩ := Finset.card_eq_two.mp h2
  have hm₁ : pl.meet A m₁ = 0 ∧ pl.meet B m₁ = 6 := by
    have : m₁ ∈ univ.filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6 := by rw [hM]; simp
    exact (mem_filter.mp this).2
  have hm₂ : pl.meet A m₂ = 0 ∧ pl.meet B m₂ = 6 := by
    have : m₂ ∈ univ.filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6 := by rw [hM]; simp
    exact (mem_filter.mp this).2
  -- a point `R ∈ B ∩ m₁` off `m₂`
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := B.filter fun Q => pl.inc Q m₁) (p := fun Q => pl.inc Q m₂)
  have h12 : ((B.filter fun Q => pl.inc Q m₁).filter fun Q => pl.inc Q m₂).card ≤ 1 := by
    rw [Finset.filter_filter]; exact pl.card_two_lines_le_one B hne
  have h6 : (B.filter fun Q => pl.inc Q m₁).card = 6 := hm₁.2
  obtain ⟨R, hR⟩ : ((B.filter fun Q => pl.inc Q m₁).filter fun Q => ¬ pl.inc Q m₂).Nonempty := by
    rw [← Finset.card_pos]; omega
  simp only [mem_filter] at hR
  obtain ⟨⟨hRB, hR1⟩, hR2⟩ := hR
  -- `X = B \ (m₁ ∪ m₂)` has at most two points
  set X := B.filter fun Q => ¬ (pl.inc Q m₁ ∨ pl.inc Q m₂) with hXdef
  have hX : X.card ≤ 2 := by
    have hu := Finset.card_union_add_card_inter (B.filter fun Q => pl.inc Q m₁)
      (B.filter fun Q => pl.inc Q m₂)
    have hdisj : Disjoint X ((B.filter fun Q => pl.inc Q m₁) ∪ (B.filter fun Q => pl.inc Q m₂)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [hXdef, mem_filter, mem_union] at hz hz'
      tauto
    have hsubB : X ∪ ((B.filter fun Q => pl.inc Q m₁) ∪ (B.filter fun Q => pl.inc Q m₂)) ⊆ B := by
      intro z hz
      simp only [hXdef, mem_filter, mem_union] at hz
      tauto
    have hcB := Finset.card_le_card hsubB
    rw [Finset.card_union_of_disjoint hdisj] at hcB
    have hinter : (B.filter fun Q => pl.inc Q m₁) ∩ (B.filter fun Q => pl.inc Q m₂)
        ⊆ B.filter fun Q => pl.inc Q m₁ ∧ pl.inc Q m₂ := by
      intro z hz
      simp only [mem_filter, mem_inter] at hz ⊢
      tauto
    have hi := (Finset.card_le_card hinter).trans (pl.card_two_lines_le_one B hne)
    have h6' : (B.filter fun Q => pl.inc Q m₂).card = 6 := hm₂.2
    omega
  have hRX : R ∉ X := fun h => (mem_filter.mp h).2 (Or.inl hR1)
  have hXs := pl.pencil_sum_int X R
  rw [if_neg hRX] at hXs
  -- the lines of type `(0,3)` through `R` each meet `X`
  have hpt1 : ∀ ℓ ∈ pl.pencil R,
      (if pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 3 then (1 : ℤ) else 0) ≤ pl.meet X ℓ := by
    intro ℓ hℓ
    rw [pl.mem_pencil] at hℓ
    split_ifs with h
    · have hn1 : m₁ ≠ ℓ := by rintro rfl; omega
      have hn2 : m₂ ≠ ℓ := by rintro rfl; omega
      have a1 := pl.meet_filter_le_one B hn1
      have a2 := pl.meet_filter_le_one B hn2
      have hsub : B.filter (fun z => pl.inc z ℓ) ⊆ (X.filter fun z => pl.inc z ℓ)
          ∪ ((B.filter fun Q => pl.inc Q m₁).filter fun z => pl.inc z ℓ)
          ∪ ((B.filter fun Q => pl.inc Q m₂).filter fun z => pl.inc z ℓ) := by
        intro z hz
        simp only [mem_filter, mem_union, hXdef] at hz ⊢
        tauto
      have c0 := Finset.card_le_card hsub
      have c1 := Finset.card_union_le ((X.filter fun z => pl.inc z ℓ)
          ∪ ((B.filter fun Q => pl.inc Q m₁).filter fun z => pl.inc z ℓ))
        ((B.filter fun Q => pl.inc Q m₂).filter fun z => pl.inc z ℓ)
      have c2 := Finset.card_union_le (X.filter fun z => pl.inc z ℓ)
        ((B.filter fun Q => pl.inc Q m₁).filter fun z => pl.inc z ℓ)
      have : pl.meet B ℓ ≤ pl.meet X ℓ + 1 + 1 := by
        unfold meet at a1 a2 ⊢; omega
      have : 1 ≤ pl.meet X ℓ := by omega
      exact_mod_cast this
    · exact_mod_cast Nat.zero_le _
  -- and there are at least three of them
  have hpt2 : ∀ ℓ ∈ pl.pencil R, 3 * ((pl.meet B ℓ : ℤ) - 1)
      ≤ (if pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 3 then (6 : ℤ) else 0)
        + (if pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6 then (12 : ℤ) else 0) + eps pl B A ℓ := by
    intro ℓ hℓ
    rw [pl.mem_pencil] at hℓ
    have hv := pl.one_le_meet hRB hℓ
    rcases typeB hw ha hb hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2 | h2⟩
    · simp [eps, h1, h2]
    · simp [eps, h1, h2]
    · simp [eps, h1, h2]
    · simp [eps, h1, h2]
    · simp [eps, h1, h2]
    · exact absurd ⟨h1, h2⟩ (no_0_9 hw ha hb ℓ ·)
  -- at most one `(0,6)`-line through `R`
  have hk : ((pl.pencil R).filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6).card ≤ 1 := by
    have : ((pl.pencil R).filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6) ⊆ {m₁} := by
      intro ℓ hℓ
      rw [mem_filter, pl.mem_pencil] at hℓ
      have : ℓ ∈ univ.filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6 := by simp [hℓ.2]
      rw [hM] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · simp
      · exact absurd hℓ.1 hR2
    exact (Finset.card_le_card this).trans (by simp)
  have hs1 := Finset.sum_le_sum hpt1
  have hs2 := Finset.sum_le_sum hpt2
  have hBs := pl.pencil_sum_int B R
  rw [if_pos hRB, hb] at hBs
  rw [sum_ind] at hs1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ind, sum_ind,
    pencil_eps_B hw ha hb hRB] at hs2
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, pl.card_pencil,
    nsmul_eq_mul, hBs] at hs2
  push_cast at hs2 hXs
  have hk' : (((pl.pencil R).filter fun ℓ => pl.meet A ℓ = 0 ∧ pl.meet B ℓ = 6).card : ℤ) ≤ 1 := by
    exact_mod_cast hk
  have hX' : (X.card : ℤ) ≤ 2 := by exact_mod_cast hX
  linarith

/-- No word with `(a, b) = (16, 13)`. -/
lemma no_16_13 : False := by
  have hA := count_A hw ha hb
  have hB := count_B hw ha hb
  have h09 : nT pl A B 0 9 = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro m hm
    exact no_0_9 hw ha hb m (mem_filter.mp hm).2
  have h60 := nT_6_0_le_one hw ha hb
  have : nT pl A B 0 6 = 2 ∨ (nT pl A B 0 6 = 3 ∧ 1 ≤ nT pl A B 4 1) := by omega
  rcases this with h | ⟨h, h'⟩
  · exact not_two_0_6 hw ha hb h
  · exact not_three_0_6 hw ha hb h h'

end Case1613

/-- **Proposition `w29`** (combinatorial form): for `n = 18` there are no disjoint `A`, `B` with
`|A| + |B| = 29` such that every line meets `A` and `B` in congruent numbers mod `3`. -/
theorem no_weight_29 (hw : IsTernaryDual pl A B) (h29 : A.card + B.card = 29) : False := by
  -- `a ≡ b (mod 3)`, since `∑_ℓ u = 19 a` and `∑_ℓ v = 19 b`
  have hmod : A.card % 3 = B.card % 3 := by
    have h1 := pl.sum_meet A
    have h2 := pl.sum_meet B
    have e : (∑ ℓ, pl.meet A ℓ) % 3 = (∑ ℓ, pl.meet B ℓ) % 3 := by
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun ℓ _ => hw.2 ℓ, ← Finset.sum_nat_mod]
    rw [h1, h2] at e
    omega
  have hab : 10 ≤ A.card ∧ 10 ≤ B.card := by
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · obtain ⟨y, hy⟩ : B.Nonempty := by rw [← Finset.card_pos]; omega
      have := le_of_mem hw.symm hy
      omega
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have h1 := le_of_mem hw hx
      obtain ⟨y, hy⟩ : B.Nonempty := by rw [← Finset.card_pos]; omega
      have h2 := le_of_mem hw.symm hy
      omega
  have : (A.card = 19 ∧ B.card = 10) ∨ (A.card = 16 ∧ B.card = 13) ∨
      (A.card = 13 ∧ B.card = 16) ∨ (A.card = 10 ∧ B.card = 19) := by omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_19_10 hw h1 h2
  · exact no_16_13 hw h1 h2
  · exact no_16_13 hw.symm h2 h1
  · exact no_19_10 hw.symm h2 h1

/-- **Proposition `w29`.**  For `n = 18`, `C₃^⊥` has no word of weight `29`. -/
theorem no_word_weight_29 (pl : ProjectivePlane P L 18) (w : P → ZMod 3) (hw : InDual3 pl w)
    (h : weight3 w = 29) : False := by
  rw [inDual_iff] at hw
  rw [weight3_eq] at h
  exact no_weight_29 hw h

end Eighteen

end ProjectivePlane

end Plane18
