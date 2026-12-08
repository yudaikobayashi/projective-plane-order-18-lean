import Plane18.FixedStructure
import Plane18.Partial.OrbitDecomp
import Plane18.Partial.Order5.W28

/-!
# Order-5 collineations: Lemmas `o5tools` and `o5local` from the plane

Paper `plane18-collineation-groups/paper/main.tex`, Lemma `o5tools` ((T1)–(T3)) and
Lemma `o5local`. Unlike `W28.lean` (where these identities are fields of `O5Data`), they are
proved here in a projective plane `pl` with a collineation `σ`, `σ⁵ = 1`, directly from the
incidence axioms. The order `n` of the plane is arbitrary.

Notation. `IsFree x`: `x` lies on no fixed line. `IsExt ℓ`: `ℓ` is not fixed and contains no
fixed point (an exterior line). `joinL x y`: a line through `x` and `y` (the line, if `x ≠ y`).
For a fixed point `P` and a point `z ≠ P`, the *class* of `z` at `P` is `cls P z`, the
`σ`-orbit of the line `P z`; so the class of a free orbit `𝒳 = orb x` at `P` is `cls P x`
(`c_P(𝒳)` in the paper), and for a non-fixed point `q` of a fixed line `L ∌ P` the class
`cls P q` is `g_P(L)(y)`, `y` the label of the orbit of `q`.

The paper's identities count orbits `ℰ` of exterior lines; here the same identities are stated
at a point, counting the exterior lines through it (as in the paper's proofs):

* `count_at_point`: the common core. For non-fixed `z` and a non-fixed `w` with `z ∉ orb w`,
  `Σ_{fixed ℓ ∋ z} |ℓ ∩ orb w| + Σ_{exterior ℓ ∋ z} |ℓ ∩ orb w|
    + #{P fixed : P z not fixed, cls P z = cls P w} = 5`.
* `T1`: `q ∈ L`, `q' ∈ L'` non-fixed, `L ≠ L'` fixed lines:
  `Σ_{exterior ℓ ∋ q} |ℓ ∩ orb q'| + #{P fixed, P ∉ L ∪ L' : cls P q = cls P q'} = 5`;
  `meet_ext_le_one`: an exterior line meets `orb q'` in at most one point, so the sum counts the
  exterior lines `ℓ ∋ q` with `ℓ ∩ L' ∈ orb q'`, i.e. the words with `f(L) = y`, `f(L') = y'`.
* `T2`: `q ∈ L` non-fixed, `x` free:
  `Σ_{exterior ℓ ∋ q} |ℓ ∩ orb x| + #{P fixed, P ∉ L : cls P x = cls P q} = 5`.
* `T3`: `x`, `x'` free, `x ∉ orb x'`:
  `Σ_{exterior ℓ ∋ x} |ℓ ∩ orb x'| + #{P fixed : cls P x = cls P x'} = 5`.
* `meet_join_le_one`, `meet_join_pos_iff`: a line `m ∋ P` (`P` fixed, `m` not fixed) meets an
  orbit of non-fixed points in at most one point, and meets `orb w` iff `orb m = cls P w`.
* `local_parity` (Lemma `o5local`): if `S` is a set of points with `|ℓ ∩ S| ≡ ε` for all lines
  (an invariant word `(S, ε)` of the extended code), `P` fixed and `m ∋ P` a non-fixed line, then
  `[P ∈ S] + #{fixed L ∌ P : m ∩ L ∈ S} + #{free y ∈ S on m} ≡ ε (mod 2)`. For a reduced
  invariant word the middle term counts the items `L ∈ J` in the class `orb m` (the lines `L`
  with `m ∩ L` in the orbit `y_L`), and the last term the items `𝒳 ∈ U` in that class
  (`free_on_line_eq_orbits`: one free point of `S` on `m` per such orbit).
* `O5Data.items_ne_one`, `O5Data.items_two` (the "in particular" of Lemma `o5local`, for the
  abstract `ReducedWord` of `W28.lean`): the number of items at a fixed point is not `1`, and if it
  is `2` both are in one class.

Not formalised: the passage from these point-wise identities to the orbit-level statements with
labels in `Fin 3` (the fields `T3`, `T4`, `T5` of `O5Data`), which needs a choice of labels and
the identification of orbits of exterior lines with words.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5
namespace Geom

open Collineation

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
  (σ : Collineation pl)

/-! ### Powers of an element of order dividing `5` -/

lemma fix_of_pow_fix {α : Type*} {g : Equiv.Perm α} (hg : g ^ 5 = 1) {a : α} {k : ℕ}
    (hk : k % 5 ≠ 0) (h : (g ^ k) a = a) : g a = a := by
  have hj : ∀ j : ℕ, (g ^ (k * j)) a = a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h, ih]
  obtain ⟨j, hj1⟩ : ∃ j, (k * j) % 5 = 1 := by
    have : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact ⟨1, by rw [Nat.mul_mod, h1]⟩
    · exact ⟨3, by rw [Nat.mul_mod, h1]⟩
    · exact ⟨2, by rw [Nat.mul_mod, h1]⟩
    · exact ⟨4, by rw [Nat.mul_mod, h1]⟩
  have := hj j
  rwa [← pow_mod_eq_of_pow_eq_one hg, hj1, pow_one] at this

lemma moved_of_mem_orb {α : Type*} [Fintype α] {g : Equiv.Perm α} {w y : α}
    (hw : g w ≠ w) (hy : y ∈ orb g w) : g y ≠ y := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hy
  intro h
  apply hw
  have : (g ^ k) (g w) = (g ^ k) w := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact h
  exact (g ^ k).injective this

/-- Two points of one orbit: `b = σ^k a` with `k % 5 ≠ 0` if `a ≠ b`. -/
lemma exists_pow_of_mem_orb {α : Type*} [Fintype α] {g : Equiv.Perm α} (hg : g ^ 5 = 1)
    {w a b : α} (ha : a ∈ orb g w) (hb : b ∈ orb g w) (hab : a ≠ b) :
    ∃ k, k % 5 ≠ 0 ∧ (g ^ k) a = b := by
  have hb' : b ∈ orb g a := by
    rw [orb_eq_of_mem hg (by norm_num) ha]; exact hb
  obtain ⟨k, hk⟩ := mem_orb.mp hb'
  refine ⟨k, fun h0 => hab ?_, hk⟩
  rw [← hk, ← pow_mod_eq_of_pow_eq_one hg, h0, pow_zero, Equiv.Perm.one_apply]

/-! ### Notions -/

/-- `x` lies on no fixed line. -/
def IsFree (x : P) : Prop := ∀ ℓ, σ.toL ℓ = ℓ → ¬ pl.inc x ℓ

/-- An exterior line: not fixed, and through no fixed point. -/
def IsExt (ℓ : L) : Prop := σ.toL ℓ ≠ ℓ ∧ ∀ x, pl.inc x ℓ → σ.toP x ≠ x

lemma exists_line (x y : P) : ∃ ℓ : L, pl.inc x ℓ ∧ pl.inc y ℓ := by
  by_cases h : x = y
  · subst h
    obtain ⟨ℓ, hℓ⟩ := exists_line_through pl x
    exact ⟨ℓ, hℓ, hℓ⟩
  · exact (pl.line_through x y h).exists

variable (pl) in
/-- A line through `x` and `y`. -/
noncomputable def joinL (x y : P) : L := (exists_line (pl := pl) x y).choose

lemma inc_joinL_left (x y : P) : pl.inc x (joinL pl x y) := (exists_line x y).choose_spec.1

lemma inc_joinL_right (x y : P) : pl.inc y (joinL pl x y) := (exists_line x y).choose_spec.2

lemma eq_joinL {x y : P} (hxy : x ≠ y) {ℓ : L} (hx : pl.inc x ℓ) (hy : pl.inc y ℓ) :
    ℓ = joinL pl x y :=
  line_eq_of_two_points pl hxy hx hy (inc_joinL_left x y) (inc_joinL_right x y)

variable {σ}

lemma inc_pow_iff (k : ℕ) (x : P) (ℓ : L) :
    pl.inc ((σ.toP ^ k) x) ((σ.toL ^ k) ℓ) ↔ pl.inc x ℓ := inc_pow σ k x ℓ

lemma pow_fixed_P {P0 : P} (hP : σ.toP P0 = P0) (k : ℕ) : (σ.toP ^ k) P0 = P0 :=
  Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hP k

lemma pow_fixed_L {ℓ : L} (hℓ : σ.toL ℓ = ℓ) (k : ℕ) : (σ.toL ^ k) ℓ = ℓ :=
  Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hℓ k

/-- `σ^k (P z) = P (σ^k z)` for a fixed point `P`. -/
lemma pow_joinL {P0 z : P} (hP : σ.toP P0 = P0) (hz : P0 ≠ z) (k : ℕ) :
    (σ.toL ^ k) (joinL pl P0 z) = joinL pl P0 ((σ.toP ^ k) z) := by
  have hz' : P0 ≠ (σ.toP ^ k) z := by
    intro h
    apply hz
    have : (σ.toP ^ k) P0 = (σ.toP ^ k) z := by rw [pow_fixed_P hP]; exact h
    exact (σ.toP ^ k).injective this
  apply eq_joinL hz'
  · have := (inc_pow_iff (σ := σ) k P0 (joinL pl P0 z)).mpr (inc_joinL_left _ _)
    rwa [pow_fixed_P hP] at this
  · exact (inc_pow_iff k z _).mpr (inc_joinL_right _ _)

variable (σ) in
/-- The class of `z` at the fixed point `P`: the orbit of the line `P z`. -/
noncomputable def cls (P0 z : P) : Finset L := orb σ.toL (joinL pl P0 z)

variable (hσP : σ.toP ^ 5 = 1) (hσL : σ.toL ^ 5 = 1)

include hσP hσL in
/-- A non-fixed line through a fixed point meets an orbit of non-fixed points at most once. -/
lemma meet_join_le_one {P0 : P} (hP : σ.toP P0 = P0) {m : L} (hPm : pl.inc P0 m)
    (hm : σ.toL m ≠ m) {w : P} (hw : σ.toP w ≠ w) : pl.meet (orb σ.toP w) m ≤ 1 := by
  rw [ProjectivePlane.meet, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  by_contra hab
  obtain ⟨k, hk, rfl⟩ := exists_pow_of_mem_orb hσP ha.1 hb.1 hab
  have haP : P0 ≠ a := fun h => moved_of_mem_orb hw ha.1 (by rw [← h]; exact hP)
  have hma : m = joinL pl P0 a := eq_joinL haP hPm ha.2
  have : (σ.toL ^ k) m = m := by
    rw [hma, pow_joinL hP haP, ← hma]
    exact (eq_joinL (fun h => moved_of_mem_orb hw hb.1 (by rw [← h]; exact hP)) hPm hb.2).symm
  exact hm (fix_of_pow_fix hσL hk this)

include hσL in
/-- The line `P z` meets `orb w` iff `z` and `w` are in the same class at `P`. -/
lemma meet_join_pos_iff {P0 : P} (hP : σ.toP P0 = P0) {z w : P}
    (hw : σ.toP w ≠ w) :
    0 < pl.meet (orb σ.toP w) (joinL pl P0 z) ↔ cls σ P0 z = cls σ P0 w := by
  have hPw : P0 ≠ w := fun h => hw (by rw [← h]; exact hP)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h
    simp only [Finset.mem_filter] at ha
    have haP : P0 ≠ a := fun h => moved_of_mem_orb hw ha.1 (by rw [← h]; exact hP)
    obtain ⟨k, hk⟩ := mem_orb.mp ha.1
    have h1 : joinL pl P0 z = (σ.toL ^ k) (joinL pl P0 w) := by
      rw [pow_joinL hP hPw, hk]
      exact eq_joinL haP (inc_joinL_left _ _) ha.2
    have hmem : joinL pl P0 z ∈ orb σ.toL (joinL pl P0 w) := mem_orb.mpr ⟨k, h1.symm⟩
    exact orb_eq_of_mem hσL (by norm_num) hmem
  · intro h
    have hmem : joinL pl P0 z ∈ orb σ.toL (joinL pl P0 w) := by
      rw [← cls, ← h]; exact mem_orb_self _
    obtain ⟨k, hk⟩ := mem_orb.mp hmem
    refine Finset.card_pos.mpr ⟨(σ.toP ^ k) w, Finset.mem_filter.mpr ⟨mem_orb.mpr ⟨k, rfl⟩, ?_⟩⟩
    rw [← hk]
    exact (inc_pow_iff k w _).mpr (inc_joinL_right _ _)

include hσP hσL in
lemma meet_join_eq_ite {P0 : P} (hP : σ.toP P0 = P0) {z w : P} (hPz : P0 ≠ z)
    (hzl : σ.toL (joinL pl P0 z) ≠ joinL pl P0 z) (hw : σ.toP w ≠ w) :
    pl.meet (orb σ.toP w) (joinL pl P0 z) = if cls σ P0 z = cls σ P0 w then 1 else 0 := by
  have h1 := meet_join_le_one hσP hσL hP (inc_joinL_left P0 z) hzl hw
  have h2 := meet_join_pos_iff (z := z) hσL hP hw
  split_ifs with h
  · have := h2.mpr h; omega
  · have : ¬ 0 < pl.meet (orb σ.toP w) (joinL pl P0 z) := fun h' => h (h2.mp h')
    omega

include hσP in
lemma card_orb_moved {w : P} (hw : σ.toP w ≠ w) : (orb σ.toP w).card = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orb_card_moved hσP hw

/-- Each point of `T` (not `z`) lies on exactly one line through `z`. -/
lemma sum_meet_pencil (z : P) (T : Finset P) (hz : z ∉ T) :
    ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc z ℓ), pl.meet T ℓ = T.card := by
  have h1 : ∀ y ∈ T, (∑ ℓ ∈ univ.filter (fun ℓ => pl.inc z ℓ),
      if pl.inc y ℓ then 1 else 0) = 1 := by
    intro y hy
    rw [← Finset.card_filter, Finset.filter_filter, pl.card_lines_through z y,
      if_neg (fun h => hz (by rw [h]; exact hy))]
  simp only [ProjectivePlane.meet, Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

include hσP hσL in
/-- The common core of (T1)–(T3): counting the points of `orb w` on the lines through `z`. -/
theorem count_at_point {z w : P} (hz : σ.toP z ≠ z) (hw : σ.toP w ≠ w)
    (hzw : z ∉ orb σ.toP w) :
    (∑ ℓ ∈ univ.filter (fun ℓ => pl.inc z ℓ ∧ σ.toL ℓ = ℓ), pl.meet (orb σ.toP w) ℓ) +
      (∑ ℓ ∈ univ.filter (fun ℓ => pl.inc z ℓ ∧ IsExt σ ℓ), pl.meet (orb σ.toP w) ℓ) +
      (univ.filter fun P0 => σ.toP P0 = P0 ∧ σ.toL (joinL pl P0 z) ≠ joinL pl P0 z ∧
        cls σ P0 z = cls σ P0 w).card = 5 := by
  set O : Finset P := orb σ.toP w with hO
  have h0 := sum_meet_pencil (pl := pl) z O hzw
  rw [card_orb_moved hσP hw] at h0
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun ℓ => σ.toL ℓ = ℓ)] at h0
  rw [← Finset.sum_filter_add_sum_filter_not ((univ.filter fun ℓ => pl.inc z ℓ).filter
    fun ℓ => ¬ σ.toL ℓ = ℓ) (fun ℓ => ∀ x, pl.inc x ℓ → σ.toP x ≠ x)] at h0
  have e1 : ((univ.filter fun ℓ => pl.inc z ℓ).filter fun ℓ => σ.toL ℓ = ℓ) =
      univ.filter (fun ℓ => pl.inc z ℓ ∧ σ.toL ℓ = ℓ) := by
    rw [Finset.filter_filter]
  have e2 : (((univ.filter fun ℓ => pl.inc z ℓ).filter fun ℓ => ¬ σ.toL ℓ = ℓ).filter
      fun ℓ => ∀ x, pl.inc x ℓ → σ.toP x ≠ x) = univ.filter (fun ℓ => pl.inc z ℓ ∧ IsExt σ ℓ) := by
    ext ℓ
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, IsExt]; tauto
  rw [e1, e2] at h0
  -- the lines through `z` with a fixed point
  have h3 : ∑ ℓ ∈ (((univ.filter fun ℓ => pl.inc z ℓ).filter fun ℓ => ¬ σ.toL ℓ = ℓ).filter
      fun ℓ => ¬ ∀ x, pl.inc x ℓ → σ.toP x ≠ x), pl.meet O ℓ =
      ∑ P0 ∈ univ.filter (fun P0 => σ.toP P0 = P0 ∧ σ.toL (joinL pl P0 z) ≠ joinL pl P0 z),
        pl.meet O (joinL pl P0 z) := by
    symm
    refine Finset.sum_bij (fun P0 _ => joinL pl P0 z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro P0 hP0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP0 ⊢
      exact ⟨⟨inc_joinL_right _ _, hP0.2⟩, fun h => h P0 (inc_joinL_left _ _) hP0.1⟩
    · intro P1 h1 P2 h2 h12
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      by_contra hne
      apply h1.2
      exact σ.fixed_line_of_fixed_points h1.1 h2.1 hne (inc_joinL_left _ _)
        (h12 ▸ inc_joinL_left _ _)
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      push Not at hℓ
      obtain ⟨⟨hzl, hfix⟩, x, hx, hxf⟩ := hℓ
      have hxz : x ≠ z := fun h => hz (h ▸ hxf)
      have hl : ℓ = joinL pl x z := eq_joinL hxz hx hzl
      refine ⟨x, ?_, hl.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxf, hl ▸ hfix⟩
  rw [h3] at h0
  have h4 : ∑ P0 ∈ univ.filter (fun P0 => σ.toP P0 = P0 ∧ σ.toL (joinL pl P0 z) ≠ joinL pl P0 z),
      pl.meet O (joinL pl P0 z) = (univ.filter fun P0 => σ.toP P0 = P0 ∧
        σ.toL (joinL pl P0 z) ≠ joinL pl P0 z ∧ cls σ P0 z = cls σ P0 w).card := by
    have hf : (univ.filter fun P0 => σ.toP P0 = P0 ∧ σ.toL (joinL pl P0 z) ≠ joinL pl P0 z ∧
        cls σ P0 z = cls σ P0 w) = (univ.filter fun P0 => σ.toP P0 = P0 ∧
        σ.toL (joinL pl P0 z) ≠ joinL pl P0 z).filter fun P0 => cls σ P0 z = cls σ P0 w := by
      ext P0; simp [and_assoc]
    rw [hf, Finset.card_filter]
    refine Finset.sum_congr rfl fun P0 hP0 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP0
    exact meet_join_eq_ite hσP hσL hP0.1 (fun h => hz (by rw [← h]; exact hP0.1)) hP0.2 hw
  rw [h4] at h0
  omega

/-! ### (T1)–(T3) -/

lemma free_of_mem_orb {x y : P} (hxf : IsFree σ x) (hy : y ∈ orb σ.toP x) : IsFree σ y := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hy
  intro ℓ hℓ h
  apply hxf ℓ hℓ
  rwa [← pow_fixed_L hℓ k, inc_pow_iff] at h

lemma inc_of_mem_orb {q y : P} {L' : L} (hL' : σ.toL L' = L') (hq : pl.inc q L')
    (hy : y ∈ orb σ.toP q) : pl.inc y L' := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hy
  rw [← pow_fixed_L hL' k, inc_pow_iff]; exact hq

/-- A non-fixed point of a fixed line `L` lies on no other fixed line. -/
lemma fixed_lines_through_eq {q : P} {L' : L} (hL : σ.toL L' = L') (hqL : pl.inc q L')
    (hq : σ.toP q ≠ q) : univ.filter (fun ℓ => pl.inc q ℓ ∧ σ.toL ℓ = ℓ) = {L'} := by
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hqℓ, hℓ⟩
    by_contra hne
    exact hq (σ.fixed_point_of_fixed_lines hℓ hL hne hqℓ hqL)
  · rintro rfl; exact ⟨hqL, hL⟩

/-- For `q` non-fixed on the fixed line `L` and `P` fixed: `P q` is fixed iff `P ∈ L`. -/
lemma join_fixed_iff {P0 q : P} {L' : L} (hP : σ.toP P0 = P0) (hL : σ.toL L' = L')
    (hqL : pl.inc q L') (hq : σ.toP q ≠ q) :
    σ.toL (joinL pl P0 q) = joinL pl P0 q ↔ pl.inc P0 L' := by
  have hPq : P0 ≠ q := fun h => hq (by rw [← h]; exact hP)
  constructor
  · intro h
    have : joinL pl P0 q ∈ univ.filter (fun ℓ => pl.inc q ℓ ∧ σ.toL ℓ = ℓ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨inc_joinL_right _ _, h⟩
    rw [fixed_lines_through_eq hL hqL hq, Finset.mem_singleton] at this
    rw [← this]; exact inc_joinL_left _ _
  · intro h
    rw [← eq_joinL hPq h hqL]; exact hL

/-- Two lines: a line `ℓ ≠ L'` meets a set of points of `L'` at most once. -/
lemma meet_le_one_of_subset_line {T : Finset P} {L' ℓ : L} (hT : ∀ y ∈ T, pl.inc y L')
    (hne : ℓ ≠ L') : pl.meet T ℓ ≤ 1 := by
  rw [ProjectivePlane.meet, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact point_eq_of_two_lines pl hne ha.2 (hT a ha.1) hb.2 (hT b hb.1)

/-- In (T1) the sum counts exterior lines: each meets `orb q'` (on `L'`) at most once. -/
lemma meet_ext_le_one {q' : P} {L' ℓ : L} (hL' : σ.toL L' = L') (hq'L' : pl.inc q' L')
    (hℓ : IsExt σ ℓ) : pl.meet (orb σ.toP q') ℓ ≤ 1 :=
  meet_le_one_of_subset_line (fun _ hy => inc_of_mem_orb hL' hq'L' hy)
    (fun h => hℓ.1 (h ▸ hL'))

include hσP hσL in
/-- **(T1)** of Lemma `o5tools`, at a point `q` of the orbit `y` on `L`. -/
theorem T1 {q q' : P} {L1 L2 : L} (hL1 : σ.toL L1 = L1) (hL2 : σ.toL L2 = L2) (h12 : L1 ≠ L2)
    (hqL : pl.inc q L1) (hq'L : pl.inc q' L2) (hq : σ.toP q ≠ q) (hq' : σ.toP q' ≠ q') :
    (∑ ℓ ∈ univ.filter (fun ℓ => pl.inc q ℓ ∧ IsExt σ ℓ), pl.meet (orb σ.toP q') ℓ) +
      (univ.filter fun P0 => σ.toP P0 = P0 ∧ ¬ pl.inc P0 L1 ∧ ¬ pl.inc P0 L2 ∧
        cls σ P0 q = cls σ P0 q').card = 5 := by
  have hqq' : q ∉ orb σ.toP q' := fun h =>
    hq (σ.fixed_point_of_fixed_lines hL1 hL2 h12 hqL (inc_of_mem_orb hL2 hq'L h))
  have h := count_at_point hσP hσL hq hq' hqq'
  rw [fixed_lines_through_eq hL1 hqL hq, Finset.sum_singleton] at h
  have hm0 : pl.meet (orb σ.toP q') L1 = 0 := by
    rw [ProjectivePlane.meet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyL
    exact moved_of_mem_orb hq' hy
      (σ.fixed_point_of_fixed_lines hL1 hL2 h12 hyL (inc_of_mem_orb hL2 hq'L hy))
  rw [hm0, zero_add] at h
  refine (congrArg (_ + ·) (congrArg Finset.card ?_)).trans h
  ext P0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hP, h1, -, hc⟩
    exact ⟨hP, fun h' => h1 ((join_fixed_iff hP hL1 hqL hq).mp h'), hc⟩
  · rintro ⟨hP, hj, hc⟩
    have h1 : ¬ pl.inc P0 L1 := fun h' => hj ((join_fixed_iff hP hL1 hqL hq).mpr h')
    refine ⟨hP, h1, fun h2 => ?_, hc⟩
    -- `P ∈ L2`: the class of `q'` at `P` is `{L2}`, so `q ∈ L2`
    have hPq' : P0 ≠ q' := fun h => hq' (by rw [← h]; exact hP)
    have hj2 : joinL pl P0 q' = L2 := (eq_joinL hPq' h2 hq'L).symm
    have hmem : joinL pl P0 q ∈ orb σ.toL L2 := by
      rw [← hj2, ← cls, ← hc]; exact mem_orb_self _
    obtain ⟨k, hk⟩ := mem_orb.mp hmem
    rw [pow_fixed_L hL2] at hk
    exact hq (σ.fixed_point_of_fixed_lines hL1 hL2 h12 hqL (hk ▸ inc_joinL_right _ _))

include hσP hσL in
/-- **(T2)** of Lemma `o5tools`, at a point `q` of the orbit `y` on `L`, for a free orbit. -/
theorem T2 {q x : P} {L1 : L} (hL1 : σ.toL L1 = L1) (hqL : pl.inc q L1) (hq : σ.toP q ≠ q)
    (hx : σ.toP x ≠ x) (hxf : IsFree σ x) :
    (∑ ℓ ∈ univ.filter (fun ℓ => pl.inc q ℓ ∧ IsExt σ ℓ), pl.meet (orb σ.toP x) ℓ) +
      (univ.filter fun P0 => σ.toP P0 = P0 ∧ ¬ pl.inc P0 L1 ∧
        cls σ P0 x = cls σ P0 q).card = 5 := by
  have hqx : q ∉ orb σ.toP x := fun h => free_of_mem_orb hxf h L1 hL1 hqL
  have h := count_at_point hσP hσL hq hx hqx
  rw [fixed_lines_through_eq hL1 hqL hq, Finset.sum_singleton] at h
  have hm0 : pl.meet (orb σ.toP x) L1 = 0 := by
    rw [ProjectivePlane.meet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyL
    exact free_of_mem_orb hxf hy L1 hL1 hyL
  rw [hm0, zero_add] at h
  refine (congrArg (_ + ·) (congrArg Finset.card ?_)).trans h
  ext P0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hP, h1, hc⟩
    exact ⟨hP, fun h' => h1 ((join_fixed_iff hP hL1 hqL hq).mp h'), hc.symm⟩
  · rintro ⟨hP, hj, hc⟩
    exact ⟨hP, fun h' => hj ((join_fixed_iff hP hL1 hqL hq).mpr h'), hc.symm⟩

include hσP hσL in
/-- **(T3)** of Lemma `o5tools`, at a point `x` of the free orbit `𝒳`. -/
theorem T3 {x x' : P} (hx : σ.toP x ≠ x) (hxf : IsFree σ x) (hx' : σ.toP x' ≠ x')
    (hxx' : x ∉ orb σ.toP x') :
    (∑ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ ∧ IsExt σ ℓ), pl.meet (orb σ.toP x') ℓ) +
      (univ.filter fun P0 => σ.toP P0 = P0 ∧ cls σ P0 x = cls σ P0 x').card = 5 := by
  have h := count_at_point hσP hσL hx hx' hxx'
  have he : univ.filter (fun ℓ => pl.inc x ℓ ∧ σ.toL ℓ = ℓ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact fun ℓ _ h' => hxf ℓ h'.2 h'.1
  rw [he, Finset.sum_empty, zero_add] at h
  refine (congrArg (_ + ·) (congrArg Finset.card ?_)).trans h
  ext P0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hP, hc⟩; exact ⟨hP, fun h' => hxf _ h' (inc_joinL_right _ _), hc⟩
  · rintro ⟨hP, -, hc⟩; exact ⟨hP, hc⟩

/-! ### Lemma `o5local` -/

lemma moved_of_on_line {P0 y : P} (hP : σ.toP P0 = P0) {m : L} (hPm : pl.inc P0 m)
    (hm : σ.toL m ≠ m) (hy : pl.inc y m) (hyP : y ≠ P0) : σ.toP y ≠ y := fun h =>
  hm (σ.fixed_line_of_fixed_points hP h (Ne.symm hyP) hPm hy)

/-- **Lemma `o5local`**: for a set `S` meeting every line in `≡ ε` points (an invariant word
`(S, ε)` of the extended code), a fixed point `P` and a non-fixed line `m ∋ P` (in the class
`orb m` at `P`), `[P ∈ S] + #{fixed L ∌ P : m ∩ L ∈ S} + #{free y ∈ S on m} ≡ ε (mod 2)`. -/
theorem local_parity (S : Finset P) (ε : ℕ) (hS : ∀ ℓ, pl.meet S ℓ % 2 = ε) {P0 : P}
    (hP : σ.toP P0 = P0) {m : L} (hPm : pl.inc P0 m) (hm : σ.toL m ≠ m) :
    ((if P0 ∈ S then 1 else 0) +
      (univ.filter fun L' => σ.toL L' = L' ∧ ¬ pl.inc P0 L' ∧ ∃ y ∈ S, pl.inc y m ∧ pl.inc y L').card +
      (S.filter fun y => y ≠ P0 ∧ IsFree σ y ∧ pl.inc y m).card) % 2 = ε := by
  have h := hS m
  rw [ProjectivePlane.meet] at h
  have s1 := Finset.card_filter_add_card_filter_not (s := S.filter fun y => pl.inc y m)
    (fun y => y = P0)
  have s2 := Finset.card_filter_add_card_filter_not
    (s := (S.filter fun y => pl.inc y m).filter fun y => ¬ y = P0) (fun y => IsFree σ y)
  have e1 : ((S.filter fun y => pl.inc y m).filter fun y => y = P0).card =
      if P0 ∈ S then 1 else 0 := by
    split_ifs with h1
    · rw [Finset.card_eq_one]
      refine ⟨P0, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h' => h'.2
      · rintro rfl; exact ⟨⟨h1, hPm⟩, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hyP
      exact h1 (by rw [← hyP]; exact (Finset.mem_filter.mp hy).1)
  have e3 : (((S.filter fun y => pl.inc y m).filter fun y => ¬ y = P0).filter
      fun y => IsFree σ y) = S.filter fun y => y ≠ P0 ∧ IsFree σ y ∧ pl.inc y m := by
    ext y; simp only [Finset.mem_filter]; tauto
  have e2 : (((S.filter fun y => pl.inc y m).filter fun y => ¬ y = P0).filter
      fun y => ¬ IsFree σ y).card =
      (univ.filter fun L' => σ.toL L' = L' ∧ ¬ pl.inc P0 L' ∧
        ∃ y ∈ S, pl.inc y m ∧ pl.inc y L').card := by
    symm
    refine Finset.card_bij (fun L' hL' => (Finset.mem_filter.mp hL').2.2.2.choose) ?_ ?_ ?_
    · intro L' hL'
      have hL'' := (Finset.mem_filter.mp hL').2
      obtain ⟨hyS, hym, hyL⟩ := hL''.2.2.choose_spec
      simp only [Finset.mem_filter]
      refine ⟨⟨⟨hyS, hym⟩, fun h' => hL''.2.1 (h' ▸ hyL)⟩, fun hf => hf L' hL''.1 hyL⟩
    · intro L1 h1 L2 h2 h12
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      obtain ⟨-, hym, hyL1⟩ := h1'.2.2.choose_spec
      obtain ⟨-, -, hyL2⟩ := h2'.2.2.choose_spec
      rw [← h12] at hyL2
      by_contra hne
      have hfix := σ.fixed_point_of_fixed_lines h1'.1 h2'.1 hne hyL1 hyL2
      exact moved_of_on_line hP hPm hm hym (fun h' => h1'.2.1 (h' ▸ hyL1)) hfix
    · intro y hy
      simp only [Finset.mem_filter] at hy
      obtain ⟨⟨⟨hyS, hym⟩, hyP⟩, hnf⟩ := hy
      simp only [IsFree, not_forall, not_not] at hnf
      obtain ⟨ℓ, hℓ, hyℓ⟩ := hnf
      have hPℓ : ¬ pl.inc P0 ℓ := fun h' =>
        hm (by rw [line_eq_of_two_points pl (Ne.symm hyP) hPm hym h' hyℓ]; exact hℓ)
      have hmem : ℓ ∈ univ.filter fun L' => σ.toL L' = L' ∧ ¬ pl.inc P0 L' ∧
          ∃ y ∈ S, pl.inc y m ∧ pl.inc y L' := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hℓ, hPℓ, y, hyS, hym, hyℓ⟩
      refine ⟨ℓ, hmem, ?_⟩
      obtain ⟨-, hym', hyℓ'⟩ := (Finset.mem_filter.mp hmem).2.2.2.choose_spec
      exact point_eq_of_two_lines pl (fun h' => hm (by rw [h']; exact hℓ)) hym' hyℓ' hym hyℓ
  rw [e1] at s1
  rw [e2, e3] at s2
  omega

include hσP hσL in
/-- The free points of `S` on `m` lie in distinct orbits (the items `𝒳 ∈ U` in the class of
`m`): one point per orbit. -/
theorem free_on_line_eq_orbits (S : Finset P) {P0 : P} (hP : σ.toP P0 = P0) {m : L}
    (hPm : pl.inc P0 m) (hm : σ.toL m ≠ m) :
    (S.filter fun y => y ≠ P0 ∧ IsFree σ y ∧ pl.inc y m).card =
      ((S.filter fun y => y ≠ P0 ∧ IsFree σ y ∧ pl.inc y m).image (orb σ.toP)).card := by
  symm
  apply Finset.card_image_of_injOn
  intro y1 h1 y2 h2 h12
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
  have hy2 := moved_of_on_line hP hPm hm h2.2.2.2 h2.2.1
  have hle := meet_join_le_one hσP hσL hP hPm hm hy2
  rw [ProjectivePlane.meet, Finset.card_le_one] at hle
  have hy1 : y1 ∈ orb σ.toP y2 := by
    have : orb σ.toP y1 = orb σ.toP y2 := h12
    rw [← this]; exact mem_orb_self y1
  exact hle y1 (Finset.mem_filter.mpr ⟨hy1, h1.2.2.2⟩) y2
    (Finset.mem_filter.mpr ⟨mem_orb_self y2, h2.2.2.2⟩)

end Geom

/-! ### The "in particular" of Lemma `o5local`, for the abstract reduced words of `W28.lean` -/

namespace O5Data

variable {P0 L0 E X : Type*} [Fintype P0] [Fintype L0] [Fintype E] [Fintype X]
  (D : O5Data P0 L0 E X)

/-- The number of items at `P` in the class `M`. -/
noncomputable def items (w : ReducedWord D) (P : P0) (M : Fin 3) : ℕ :=
  (w.J.filter fun L => ¬ D.pi0.inc P L ∧ D.lab P L M = w.y L).card +
    (w.U.filter fun x => D.g x P = M).card

lemma sum_items (w : ReducedWord D) (P : P0) :
    ∑ M, D.items w P M = (w.J.filter fun L => ¬ D.pi0.inc P L).card + w.U.card := by
  simp only [items, Finset.sum_add_distrib]
  congr 1
  · have : ∀ M, (w.J.filter fun L => ¬ D.pi0.inc P L ∧ D.lab P L M = w.y L) =
        (w.J.filter fun L => ¬ D.pi0.inc P L).filter fun L => D.cls P L (w.y L) = M := by
      intro M
      ext L
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hJ, hP, h⟩; exact ⟨⟨hJ, hP⟩, ((D.lab_eq_iff hP M _).mp h).symm⟩
      · rintro ⟨⟨hJ, hP⟩, h⟩; exact ⟨hJ, hP, (D.lab_eq_iff hP M _).mpr h.symm⟩
    simp_rw [this]
    exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  · exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm

/-- Lemma `o5local`: each class at `P` contains `≡ ε + [P ∈ A]` items. -/
lemma items_parity (w : ReducedWord D) (P : P0) (M : Fin 3) :
    D.items w P M % 2 = (w.ε + if P ∈ w.A then 1 else 0) % 2 := by
  have h := w.pencil P M
  unfold items
  split_ifs at h ⊢ <;> omega

/-- Lemma `o5local`: the number of items at a fixed point is not `1`. -/
theorem items_ne_one (w : ReducedWord D) (P : P0) :
    (w.J.filter fun L => ¬ D.pi0.inc P L).card + w.U.card ≠ 1 := by
  rw [← D.sum_items w P, Fin.sum_univ_three]
  have h0 := D.items_parity w P 0
  have h1 := D.items_parity w P 1
  have h2 := D.items_parity w P 2
  omega

/-- Lemma `o5local`: if there are two items at `P`, they are in the same class. -/
theorem items_two (w : ReducedWord D) (P : P0)
    (h : (w.J.filter fun L => ¬ D.pi0.inc P L).card + w.U.card = 2) :
    ∃ M, D.items w P M = 2 := by
  rw [← D.sum_items w P, Fin.sum_univ_three] at h
  have h0 := D.items_parity w P 0
  have h1 := D.items_parity w P 1
  have h2 := D.items_parity w P 2
  by_cases a : D.items w P 0 = 2
  · exact ⟨0, a⟩
  by_cases b : D.items w P 1 = 2
  · exact ⟨1, b⟩
  refine ⟨2, ?_⟩
  omega

end O5Data

end Order5
end Plane18
