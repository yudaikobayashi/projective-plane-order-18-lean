import Mathlib
import Plane18.SmallWords.O57

/-!
# Hand parts of Proposition `o21` of `small-words.tex` (the group `7:3`)

Proposition `o21`: if a plane `Π` of order `18` admits a collineation group
`G = ⟨τ⟩ ⋊ ⟨t⟩` of order `21` (`|τ| = 7`, `|t| = 3`, `tτt⁻¹ = τ²`), then `t` is of flag type
with exactly one fixed point.  The proof uses a computer search (flag type `f = 7`, and the
subplane type); here we formalize only the elementary hand parts (`agents/o21.md`, §1–§2:
H1, H3, H4, H7).  Notation: `K` is the `49 × 49` orbit matrix of `⟨τ⟩` (row and column sums
`19`, `KKᵀ = 18I + 7J`, so rows have norm `25` and pairwise inner products `7`); a `3`-cycle of
columns under `t` is a *block*, on which a fixed row has a constant value.

* **`ℤ/7` facts** (H1, H2).
  - `affine_two_unique_fixed`: `x ↦ 2x + c` has exactly one fixed point on `ℤ/7`;
  - `H`, `threeH`: the sets `{1,2,4}` and `{3,5,6}`; `mem_H7_iff`: `H` is the subgroup of cubes
    of unity (index `2`) of `(ℤ/7)ˣ`;
  - `eq_unionOf_of_image_two`, `image_two_unionOf`: the sets `S ⊆ ℤ/7` with `2S = S` are
    exactly the unions of `{0}`, `H`, `3H`.
* **Fixed rows** (H3).
  - `fixedRow_types`: a fixed row `i ≠ i₀` of flag type, entry `1 + 3e` at `j₀`, `3y_j` on the
    other fixed columns and `a_k` on the blocks, has `e = 0`, at most one `y_j = 1` and the rest
    `0`, and is of type A (`∑ y = 0`, blocks `{2,1,1,1,1}`) or B (`∑ y = 1`, blocks `1⁵`);
  - `rowI0`: row `i₀` (all fixed entries `≡ 1`) has all fixed entries `1` and exactly one block
    of value `2`, the others `≤ 1`, with `f + 3 ∑ a = 19`;
  - `no_f19`: `f = 19` is impossible.
* **Flag type `f = 13`** (H4). `no_flag_f13`: the `13` fixed rows cannot exist (twelve of them
  would give `12` vectors in `ℚ¹¹` with Gram matrix `6I + J`, `O57.no_gram_six_one_add_J`).
* **Subplane type** (H7). `subplaneRow_types` (types S1/S2) and `three_le_card_S2`
  (`91 - 3|S₂| ≤ 84`, so `|S₂| ≥ 3`).

The computer parts (`f = 7`, the `60` Gram classes of the subplane type) are not formalized.
-/

open Finset

namespace Plane18

namespace O21

/-! ## `ℤ/7` -/

/-- `agents/o21.md`, H1: on a `τ`-orbit fixed by `t`, `t` acts as `g ↦ 2g + c`, which has
exactly one fixed point on `ℤ/7` (as `2 - 1` is invertible). -/
theorem affine_two_unique_fixed (c : ZMod 7) :
    (univ.filter fun x : ZMod 7 => 2 * x + c = x).card = 1 := by
  revert c; decide

/-- The subgroup `H = {1, 2, 4}` of `(ℤ/7)ˣ`, as a subset of `ℤ/7`. -/
def H : Finset (ZMod 7) := {1, 2, 4}

/-- The coset `3H = {3, 5, 6}`. -/
def threeH : Finset (ZMod 7) := {3, 5, 6}

theorem threeH_eq : threeH = H.image (3 * ·) := by decide

/-- `H` consists of the cube roots of unity in `ℤ/7`. -/
theorem mem_H_iff (x : ZMod 7) : x ∈ H ↔ x ^ 3 = 1 := by
  revert x; decide

/-- `H` as a subgroup of `(ℤ/7)ˣ`: the kernel of cubing. -/
def H7 : Subgroup (ZMod 7)ˣ := (powMonoidHom 3 : (ZMod 7)ˣ →* (ZMod 7)ˣ).ker

theorem mem_H7_iff (u : (ZMod 7)ˣ) : u ∈ H7 ↔ (u : ZMod 7) ∈ H := by
  rw [mem_H_iff, H7, MonoidHom.mem_ker, powMonoidHom_apply, ← Units.val_pow_eq_pow_val,
    Units.val_eq_one]

/-- `2 ∈ H`, so `2H = H` and `2·3H = 3H`. -/
theorem image_two_H : H.image (2 * ·) = H := by decide

theorem image_two_threeH : threeH.image (2 * ·) = threeH := by decide

/-- The union of `{0}`, `H`, `3H` selected by three booleans. -/
def unionOf (b0 b1 b2 : Bool) : Finset (ZMod 7) :=
  (if b0 then {0} else ∅) ∪ (if b1 then H else ∅) ∪ (if b2 then threeH else ∅)

/-- Every union of `{0}`, `H`, `3H` is invariant under multiplication by `2`. -/
theorem image_two_unionOf (b0 b1 b2 : Bool) :
    (unionOf b0 b1 b2).image (2 * ·) = unionOf b0 b1 b2 := by
  revert b0 b1 b2; decide

theorem mem_unionOf (x : ZMod 7) (b0 b1 b2 : Bool) :
    x ∈ unionOf b0 b1 b2 ↔ (b0 = true ∧ x = 0) ∨ (b1 = true ∧ x ∈ H) ∨ (b2 = true ∧ x ∈ threeH) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [unionOf]

/-- `ℤ/7` is the disjoint union of `{0}`, `H` and `3H`. -/
theorem classes (x : ZMod 7) :
    (x = 0 ∧ x ∉ H ∧ x ∉ threeH) ∨
      (x ≠ 0 ∧ x ∈ H ∧ x ∉ threeH ∧ (x = 1 ∨ x = 2 ∨ x = 4)) ∨
      (x ≠ 0 ∧ x ∉ H ∧ x ∈ threeH ∧ (x = 3 ∨ x = 5 ∨ x = 6)) := by
  revert x; decide

/-- `agents/o21.md`, H2 (`small-words.tex`, Prop. `o21`): in a fixed row or column,
`S_{ij} = 2 S_{ij}`, so `S_{ij}` is a union of `{0}`, `H = {1,2,4}` and `3H = {3,5,6}`. -/
theorem eq_unionOf_of_image_two (S : Finset (ZMod 7)) (hS : S.image (2 * ·) = S) :
    S = unionOf (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (3 ∈ S)) := by
  have h : ∀ x ∈ S, 2 * x ∈ S := fun x hx => hS ▸ mem_image_of_mem _ hx
  have h1 : 1 ∈ S → 2 ∈ S := h 1
  have h2 : 2 ∈ S → 4 ∈ S := h 2
  have h4 : 4 ∈ S → 1 ∈ S := h 4
  have h3 : 3 ∈ S → 6 ∈ S := h 3
  have h6 : 6 ∈ S → 5 ∈ S := h 6
  have h5 : 5 ∈ S → 3 ∈ S := h 5
  ext x
  rw [mem_unionOf]
  simp only [decide_eq_true_eq]
  rcases classes x with ⟨h0, hH, hT⟩ | ⟨h0, hH, hT, hx | hx | hx⟩ | ⟨h0, hH, hT, hx | hx | hx⟩ <;>
    subst_vars <;> tauto

/-! ## Row arithmetic -/

section Rows

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma sum_le_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s, f x ^ 2 :=
  Finset.sum_le_sum fun x _ => Nat.le_self_pow (by norm_num) _

private lemma sum_sq_of_le_one (b : ι → ℕ) (hb : ∀ j, b j ≤ 1) :
    ∑ j, b j ^ 2 = ∑ j, b j :=
  Finset.sum_congr rfl fun j _ => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb j) with h | h <;> simp [h]

private lemma le_sum (f : ι → ℕ) (j : ι) : f j ≤ ∑ i, f i :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)

private lemma add_le_sum [DecidableEq ι] (f : ι → ℕ) {j j' : ι} (h : j ≠ j') :
    f j + f j' ≤ ∑ i, f i := by
  have := Finset.sum_le_sum_of_subset (f := f) (subset_univ {j, j'})
  rwa [Finset.sum_pair h] at this

/-- Block values with `∑ a² = ∑ a + 2`: exactly one block has value `2`, the others are `≤ 1`. -/
theorem blocks_of_sum_sq_add_two [DecidableEq κ] (a : κ → ℕ)
    (h : ∑ k, a k ^ 2 = ∑ k, a k + 2) : ∃ k, a k = 2 ∧ ∀ k' ≠ k, a k' ≤ 1 := by
  obtain ⟨d, hd⟩ : ∃ d : κ → ℕ, d = fun k => a k ^ 2 - a k := ⟨_, rfl⟩
  have hda : ∀ k, a k ^ 2 = a k + d k := fun k => by
    have := Nat.le_self_pow (n := 2) (by norm_num) (a k); simp only [hd]; omega
  have hsum : ∑ k, d k = 2 := by
    have : ∑ k, a k ^ 2 = ∑ k, a k + ∑ k, d k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => hda k
    omega
  -- `d k = 0` iff `a k ≤ 1`, `d k = 2` iff `a k = 2`, otherwise `d k ≥ 6`
  have hd0 : ∀ k, d k = 0 → a k ≤ 1 := fun k hk => by
    have := hda k; rw [hk] at this; nlinarith
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra hc
    push Not at hc
    have : ∑ k, d k = 0 := Finset.sum_eq_zero fun k _ => hc k
    omega
  have hk2 : d k ≤ 2 := hsum ▸ le_sum d k
  have hak : a k = 2 := by
    have := hda k
    rcases Nat.lt_or_ge (a k) 3 with h3 | h3
    · interval_cases h' : a k <;> first | rfl | (norm_num at this; omega)
    · nlinarith
  have hdk : d k = 2 := by rw [hd]; simp [hak]
  refine ⟨k, hak, fun k' hk' => hd0 k' ?_⟩
  have := add_le_sum d hk'
  omega

/-- Block values with `∑ a² = ∑ a`: all blocks are `≤ 1`. -/
theorem blocks_of_sum_sq_eq (a : κ → ℕ) (h : ∑ k, a k ^ 2 = ∑ k, a k) (k : κ) : a k ≤ 1 := by
  by_contra hc
  push Not at hc
  have hlt : a k < a k ^ 2 := by nlinarith
  have : ∑ i, a i < ∑ i, a i ^ 2 :=
    Finset.sum_lt_sum (fun i _ => Nat.le_self_pow (by norm_num) _) ⟨k, mem_univ k, hlt⟩
  omega

/-- The common core of the row computations: if `∑ y + ∑ a = m` and `3 ∑ y² + ∑ a² = m + 2`,
then all `y_j ≤ 1`, `∑ y ≤ 1`, and either `∑ y = 0`, `∑ a² = ∑ a + 2` or `∑ y = 1`,
`∑ a² = ∑ a`. -/
theorem row_core (y : ι → ℕ) (a : κ → ℕ) (m : ℕ)
    (h1 : ∑ j, y j + ∑ k, a k = m) (h2 : 3 * ∑ j, y j ^ 2 + ∑ k, a k ^ 2 = m + 2) :
    (∀ j, y j ≤ 1) ∧ ∑ j, y j ≤ 1 ∧
      ((∑ j, y j = 0 ∧ ∑ k, a k ^ 2 = ∑ k, a k + 2) ∨
        (∑ j, y j = 1 ∧ ∑ k, a k ^ 2 = ∑ k, a k)) := by
  have ry := sum_le_sum_sq univ y
  have ra := sum_le_sum_sq univ a
  have hY : ∑ j, y j ^ 2 ≤ 1 := by omega
  have hy : ∀ j, y j ≤ 1 := fun j => by
    have := le_sum (fun j => y j ^ 2) j
    nlinarith
  have hs := sum_sq_of_le_one y hy
  refine ⟨hy, by omega, ?_⟩
  omega

/-- `∑ y ≤ 1` means at most one `y_j` is nonzero. -/
theorem eq_of_sum_le_one [DecidableEq ι] (y : ι → ℕ) (h : ∑ j, y j ≤ 1) {j j' : ι}
    (hj : y j = 1) (hj' : y j' = 1) : j = j' := by
  by_contra hne
  have := add_le_sum y hne
  omega

/-- `agents/o21.md`, H3 (`small-words.tex`, Prop. `o21`, flag type): a fixed row `i ≠ i₀` has
entry `1 + 3e` in the column `j₀` of `P`, entries `3 y_j` in the other fixed columns and the
value `a_k` on each block (three columns).  Row sum `19` and norm `25` give
`e + ∑ y + ∑ a = 6`, `2e + 3e² + 3∑ y² + ∑ a² = 8`, hence `e = 0`, at most one `y_j = 1` (the
others `0`), and the row is of type A (`∑ y = 0`, blocks `{2,1,1,1,1}`: one `2`, the others
`≤ 1`, sum `6`) or of type B (`∑ y = 1`, blocks `1⁵`: all `≤ 1`, sum `5`). -/
theorem fixedRow_types [DecidableEq κ] (e : ℕ) (y : ι → ℕ) (a : κ → ℕ)
    (hsum : (1 + 3 * e) + ∑ j, 3 * y j + ∑ k, 3 * a k = 19)
    (hsq : (1 + 3 * e) ^ 2 + ∑ j, (3 * y j) ^ 2 + ∑ k, 3 * a k ^ 2 = 25) :
    e = 0 ∧ (∀ j, y j ≤ 1) ∧ ∑ j, y j ≤ 1 ∧
      ((∑ j, y j = 0 ∧ ∑ k, a k = 6 ∧ ∃ k, a k = 2 ∧ ∀ k' ≠ k, a k' ≤ 1) ∨
        (∑ j, y j = 1 ∧ ∑ k, a k = 5 ∧ ∀ k, a k ≤ 1)) := by
  simp only [← Finset.mul_sum, mul_pow] at hsum hsq
  have hsq' : (1 + 3 * e) ^ 2 = 1 + 6 * e + 9 * e ^ 2 := by ring
  have hn1 : e + ∑ j, y j + ∑ k, a k = 6 := by omega
  have hn2 : 2 * e + 3 * e ^ 2 + 3 * ∑ j, y j ^ 2 + ∑ k, a k ^ 2 = 8 := by omega
  have ry := sum_le_sum_sq univ y
  have ra := sum_le_sum_sq univ a
  have hee : e ≤ e ^ 2 := Nat.le_self_pow (by norm_num) e
  have he : e = 0 := by omega
  subst he
  obtain ⟨hy, hY, hc⟩ := row_core y a 6 (by omega) (by simpa using hn2)
  refine ⟨rfl, hy, hY, ?_⟩
  rcases hc with ⟨h0, ha⟩ | ⟨h0, ha⟩
  · exact Or.inl ⟨h0, by omega, blocks_of_sum_sq_add_two a ha⟩
  · exact Or.inr ⟨h0, by omega, blocks_of_sum_sq_eq a ha⟩

/-- `agents/o21.md`, H3, row `i₀` (the orbit of `l`): all `f` fixed entries are `≡ 1 (mod 3)`,
say `1 + 3 e_j`.  Row sum `19` and norm `25` force all `e_j = 0`, `f + 3 ∑ a = 19`, and exactly
one block of value `2`, the others `≤ 1`. -/
theorem rowI0 [DecidableEq κ] (e : ι → ℕ) (a : κ → ℕ)
    (hsum : ∑ j, (1 + 3 * e j) + ∑ k, 3 * a k = 19)
    (hsq : ∑ j, (1 + 3 * e j) ^ 2 + ∑ k, 3 * a k ^ 2 = 25) :
    (∀ j, e j = 0) ∧ Fintype.card ι + 3 * ∑ k, a k = 19 ∧
      ∃ k, a k = 2 ∧ ∀ k' ≠ k, a k' ≤ 1 := by
  have hs1 : ∑ j, (1 + 3 * e j) = Fintype.card ι + 3 * ∑ j, e j := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hs2 : ∑ j, (1 + 3 * e j) ^ 2 = Fintype.card ι + 6 * ∑ j, e j + 9 * ∑ j, e j ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => (by ring : (1 + 3 * e j) ^ 2 = 1 + 6 * e j + 9 * e j ^ 2),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  rw [hs1, ← Finset.mul_sum] at hsum
  rw [hs2, ← Finset.mul_sum] at hsq
  have re := sum_le_sum_sq univ e
  have ra := sum_le_sum_sq univ a
  have hE : ∑ j, e j ^ 2 = 0 := by omega
  have he : ∀ j, e j = 0 := fun j => by
    have := le_sum (fun j => e j ^ 2) j
    nlinarith
  refine ⟨he, by omega, blocks_of_sum_sq_add_two a (by omega)⟩

/-- `agents/o21.md`, H3: `t` of flag type with `f = 19` is impossible (row `i₀` would consist of
`19` entries `1` and no other entries, so its norm would be `19 ≠ 25`). -/
theorem no_f19 [DecidableEq κ] (e : Fin 19 → ℕ) (a : κ → ℕ)
    (hsum : ∑ j, (1 + 3 * e j) + ∑ k, 3 * a k = 19)
    (hsq : ∑ j, (1 + 3 * e j) ^ 2 + ∑ k, 3 * a k ^ 2 = 25) : False := by
  obtain ⟨-, hc, k, hk, -⟩ := rowI0 e a hsum hsq
  have := le_sum a k
  simp only [Fintype.card_fin] at hc
  omega

/-- `agents/o21.md`, H7 (subplane type, `Fix t = PG(2,3)`): a fixed row has entry `1` on the
four fixed columns of its line, entries `3 y_j` on the other fixed columns and `a_k` on the
blocks.  Row sum `19` and norm `25` give `∑ y + ∑ a = 5`, `3 ∑ y² + ∑ a² = 7`, so at most one
`y_j = 1` and the row is of type S1 (`∑ y = 0`, blocks `{2,1,1,1}`) or S2 (`∑ y = 1`, blocks
`1⁴`). -/
theorem subplaneRow_types [DecidableEq κ] (y : ι → ℕ) (a : κ → ℕ)
    (hsum : 4 + ∑ j, 3 * y j + ∑ k, 3 * a k = 19)
    (hsq : 4 + ∑ j, (3 * y j) ^ 2 + ∑ k, 3 * a k ^ 2 = 25) :
    (∀ j, y j ≤ 1) ∧ ∑ j, y j ≤ 1 ∧
      ((∑ j, y j = 0 ∧ ∑ k, a k = 5 ∧ ∃ k, a k = 2 ∧ ∀ k' ≠ k, a k' ≤ 1) ∨
        (∑ j, y j = 1 ∧ ∑ k, a k = 4 ∧ ∀ k, a k ≤ 1)) := by
  simp only [← Finset.mul_sum, mul_pow] at hsum hsq
  obtain ⟨hy, hY, hc⟩ := row_core y a 5 (by omega) (by omega)
  refine ⟨hy, hY, ?_⟩
  rcases hc with ⟨h0, ha⟩ | ⟨h0, ha⟩
  · exact Or.inl ⟨h0, by omega, blocks_of_sum_sq_add_two a ha⟩
  · exact Or.inr ⟨h0, by omega, blocks_of_sum_sq_eq a ha⟩

end Rows

/-! ## Subplane type: at least three rows of type S2 -/

/-- `agents/o21.md`, H7: with `13` fixed rows of block norm `7` (type S1) or `4` (type S2) on
`12` blocks, and the column condition `∑_i a_i(β)² ≤ 7` for every block `β`, the total
`91 - 3|S₂|` is at most `84`, so at least three rows are of type S2. -/
theorem three_le_card_S2 (A : Fin 13 → Fin 12 → ℕ) (hcol : ∀ k, ∑ i, A i k ^ 2 ≤ 7)
    (hnorm : ∀ i, ∑ k, A i k ^ 2 = 7 ∨ ∑ k, A i k ^ 2 = 4) :
    3 ≤ (univ.filter fun i => ∑ k, A i k ^ 2 = 4).card := by
  have htot : ∑ i, ∑ k, A i k ^ 2 ≤ 84 := by
    rw [Finset.sum_comm]
    calc ∑ k, ∑ i, A i k ^ 2 ≤ ∑ _k : Fin 12, 7 := Finset.sum_le_sum fun k _ => hcol k
      _ = 84 := by simp
  have hcard : (univ.filter fun i => ∑ k, A i k ^ 2 = 4).card =
      ∑ i, if ∑ k, A i k ^ 2 = 4 then 1 else 0 := by
    rw [Finset.card_filter]
  have h91 : ∑ i, ∑ k, A i k ^ 2 + 3 * ∑ i : Fin 13, (if ∑ k, A i k ^ 2 = 4 then 1 else 0) =
      91 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ i : Fin 13, (∑ k, A i k ^ 2 + 3 * if ∑ k, A i k ^ 2 = 4 then 1 else 0)
        = ∑ _i : Fin 13, 7 := Finset.sum_congr rfl fun i _ => by
          rcases hnorm i with h | h <;> simp [h]
      _ = 91 := by simp
  omega

/-! ## Flag type, `f = 13` -/

/-- `agents/o21.md`, H4 (`small-words.tex`, Prop. `o21`, flag type `f = 13`): there are no
`13` fixed rows as required.  Rows are indexed by `Fin 13` (row `0` is `i₀`, the orbit of `l`),
fixed columns by `Fin 13` (column `0` is `j₀`, the orbit of `P`), and the `12` blocks by
`Fin 12`; `X i j` is the fixed-column entry and `A i k` the block value (on three columns).
Row `i₀` is `≡ 1` on all fixed columns, every fixed row is `≡ 1` at `j₀`, and the other entries
of the rows `i ≠ i₀` are `≡ 0 (mod 3)`.  Row sums are `19`, norms `25`, inner products `7`.

Row `i₀` is `1` on the fixed columns with a single block `β` of value `2`; the inner product of
row `i ≠ i₀` with row `i₀` is `1 + 6 a_i(β)` (type A) or `4 + 6 a_i(β)` (type B), so all rows
are of type A with `a_i(β) = 1`, and on the other `11` blocks the `12` rows `i ≠ i₀` have norm
`7` and inner products `1`, contradicting `O57.no_gram_six_one_add_J`. -/
theorem no_flag_f13 (X : Fin 13 → Fin 13 → ℕ) (A : Fin 13 → Fin 12 → ℕ)
    (h0 : ∀ j, X 0 j % 3 = 1) (hj0 : ∀ i, X i 0 % 3 = 1)
    (hoff : ∀ i j, i ≠ 0 → j ≠ 0 → X i j % 3 = 0)
    (hrow : ∀ i, ∑ j, X i j + 3 * ∑ k, A i k = 19)
    (hgram : ∀ i i', ∑ j, X i j * X i' j + 3 * ∑ k, A i k * A i' k =
      if i = i' then 25 else 7) : False := by
  -- row `i₀`
  have hX0 : ∀ j, X 0 j = 1 + 3 * (X 0 j / 3) := fun j => by have := h0 j; omega
  obtain ⟨he0, hc0, β, hβ, hβ'⟩ := rowI0 (fun j => X 0 j / 3) (A 0)
    (by
      have e1 : ∑ j, (1 + 3 * (X 0 j / 3)) = ∑ j, X 0 j :=
        Finset.sum_congr rfl fun j _ => (hX0 j).symm
      rw [e1, ← Finset.mul_sum]
      exact hrow 0)
    (by
      have h := hgram 0 0
      simp only [eq_self, ↓reduceIte] at h
      have e1 : ∑ j, (1 + 3 * (X 0 j / 3)) ^ 2 = ∑ j, X 0 j * X 0 j :=
        Finset.sum_congr rfl fun j _ => by rw [← hX0 j, sq]
      have e2 : ∑ k, 3 * A 0 k ^ 2 = 3 * ∑ k, A 0 k * A 0 k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e1, e2]
      exact h)
  have hrow0 : ∀ j, X 0 j = 1 := fun j => by have h1 := hX0 j; have h2 := he0 j; omega
  simp only [Fintype.card_fin] at hc0
  have hA0 : ∀ k, A 0 k = if k = β then 2 else 0 := by
    intro k
    split_ifs with hk
    · rw [hk, hβ]
    · have := add_le_sum (A 0) (Ne.symm hk)
      omega
  -- rows `i ≠ i₀` are of type A, with `a_i(β) = 1` and fixed entries `1, 0, …, 0`
  have hrowi : ∀ i, i ≠ 0 → (∀ j, X i j = if j = 0 then 1 else 0) ∧ A i β = 1 := by
    intro i hi
    have hXi0 : X i 0 = 1 + 3 * (X i 0 / 3) := by have := hj0 i; omega
    have hXij : ∀ j : Fin 12, X i j.succ = 3 * (X i j.succ / 3) := fun j => by
      have := hoff i j.succ hi (Fin.succ_ne_zero j); omega
    have hs := hrow i
    have hq := hgram i i
    simp only [eq_self, ↓reduceIte] at hq
    rw [Fin.sum_univ_succ] at hs hq
    have s1 : ∑ j : Fin 12, 3 * (X i j.succ / 3) = ∑ j : Fin 12, X i j.succ :=
      Finset.sum_congr rfl fun j _ => (hXij j).symm
    have s2 : ∑ j : Fin 12, (3 * (X i j.succ / 3)) ^ 2 = ∑ j : Fin 12, X i j.succ * X i j.succ :=
      Finset.sum_congr rfl fun j _ => by rw [← hXij j, sq]
    have s3 : ∑ k, 3 * A i k ^ 2 = 3 * ∑ k, A i k * A i k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    obtain ⟨he, hy, -, hc⟩ := fixedRow_types (X i 0 / 3) (fun j : Fin 12 => X i j.succ / 3) (A i)
      (by rw [s1, ← Finset.mul_sum, ← hXi0]; omega)
      (by rw [s2, s3, ← hXi0, sq]; omega)
    -- inner product with row `i₀`
    have hin := hgram 0 i
    simp only [Ne.symm hi, ↓reduceIte] at hin
    simp only [hrow0, one_mul, hA0, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte] at hin
    have hs' := hrow i
    rcases hc with ⟨hy0, ha, -⟩ | ⟨hy1, ha, -⟩
    · have hyz : ∀ j : Fin 12, X i j.succ / 3 = 0 := fun j => by
        have := le_sum (fun j : Fin 12 => X i j.succ / 3) j
        omega
      refine ⟨fun j => ?_, by omega⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [eq_self, ↓reduceIte]; rw [hXi0, he]
      · simp only [Fin.succ_ne_zero j, ↓reduceIte]; rw [hXij j, hyz j]
    · omega
  -- inner products of the rows `i ≠ i₀` on the blocks
  have hblk : ∀ i i' : Fin 12, ∑ k, A i.succ k * A i'.succ k = if i = i' then 8 else 2 := by
    intro i i'
    have h := hgram i.succ i'.succ
    have hx : ∑ j, X i.succ j * X i'.succ j = 1 := by
      simp [(hrowi _ (Fin.succ_ne_zero i)).1, (hrowi _ (Fin.succ_ne_zero i')).1]
    rw [hx] at h
    simp only [Fin.succ_inj] at h
    split_ifs at h ⊢ <;> omega
  let w : Fin 12 → Fin 11 → ℚ := fun i j => (A i.succ (β.succAbove j) : ℚ)
  refine O57.no_gram_six_one_add_J w fun i i' => ?_
  have h := hblk i i'
  rw [Fin.sum_univ_succAbove _ β, (hrowi _ (Fin.succ_ne_zero i)).2,
    (hrowi _ (Fin.succ_ne_zero i')).2] at h
  have h' : ∑ j : Fin 11, A i.succ (β.succAbove j) * A i'.succ (β.succAbove j) =
      if i = i' then 7 else 1 := by
    split_ifs at h ⊢ <;> omega
  simp only [w, dotProduct]
  exact_mod_cast h'

end O21

end Plane18
