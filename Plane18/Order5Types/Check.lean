import Plane18.Order5Types.PHE

/-!
# Order-5 collineations: the finite check behind `c₂ ≤ 186`

Working notes `code18/theory/o5RF/NOTES.md` §2, §4 (certificate `phe_cert.jsonl`).  The check is
recomputed here; the certificate file is not read.

**Slots.**  A word `ℰ` lies in four rows `𝒳₀, …, 𝒳₃` of `B` (by (F3), `B_{𝒳ℰ} = 2, 2, 1, 1`).  Each
row has three further non-zero entries: `2,1,1` in the rows with `B_{𝒳ℰ} = 2`, and `2,2,1` in the
rows with `B_{𝒳ℰ} = 1`.  These `12` entries are the slots `s = 3q + i` (`q` the row, `i < 3`), with
`role s` the entry and `ev s = B_{𝒳_q ℰ}`, so `con s = role s · ev s` is the contribution of the
slot to `δ(ℰ, ·)`.  Which slots belong to the same word is recorded by `r s` = the least slot with
the same word (`r s ≤ s`, `r (r s) = r s`); the slots `b` with `r b = b` (`blocks r`) are the
partners of `ℰ` with `δ > 0`.

* `dE r b = δ(ℰ, b)`, `Lr r b b' ≤ δ(b, b')` (the products inside the rows of `ℰ`);
* `c2val r = Σ_{ℰ' ≠ ℰ} C(a(ℰ,ℰ'), 2)` (the `26 − #blocks` other words have `a = 5`);
* `kills r K`: Lemma PHE for the set `K` of partners is violated by the lower bounds `Lr`.

`checkFun r` = `c2val r ≤ 186` or some set `K` of at most `6` partners is killed.  `search` runs
over all `r` (prefix by prefix, pruned by `ok`), and `search_all` (by `native_decide`) states that
`checkFun` holds for all of them; `checkFun_of` is the completeness statement used downstream.
-/

open Finset

namespace Plane18
namespace Order5Types

/-- The entry of slot `s` in its row: `2,1,1 | 2,1,1 | 2,2,1 | 2,2,1`. -/
def role (s : ℕ) : ℕ := if s % 3 = 0 then 2 else if s < 6 then 1 else if s % 3 = 1 then 2 else 1

/-- `B_{𝒳ℰ}` for the row of slot `s`: `2` for the first two rows, `1` for the last two. -/
def ev (s : ℕ) : ℕ := if s < 6 then 2 else 1

/-- Contribution of slot `s` to `δ(ℰ, ·)`. -/
def con (s : ℕ) : ℕ := role s * ev s

/-- `δ(ℰ, b)` for the partner with representative slot `b`. -/
def dE (r : ℕ → ℕ) (b : ℕ) : ℕ := ∑ s ∈ range 12, if r s = b then con s else 0

/-- `B_{𝒳_q, b}` for the partner `b`. -/
def rowB (r : ℕ → ℕ) (q b : ℕ) : ℕ :=
  ∑ i ∈ range 3, if r (3 * q + i) = b then role (3 * q + i) else 0

/-- Lower bound for `δ(b, b')`: the products in the four rows of `ℰ`. -/
def Lr (r : ℕ → ℕ) (b b' : ℕ) : ℕ := ∑ q ∈ range 4, rowB r q b * rowB r q b'

/-- Representative slots (the partners of `ℰ` with `δ > 0`). -/
def blocks (r : ℕ → ℕ) : Finset ℕ := (range 12).filter fun b => r b = b

/-- `c₂(ℰ)` computed from the slots (other words have `a = 5`, `C(5,2) = 10`). -/
def c2val (r : ℕ → ℕ) : ℕ :=
  ∑ b ∈ blocks r, (5 - dE r b).choose 2 + 10 * (26 - (blocks r).card)

/-- Table of `Qrow k 13` for `k ≤ 12`. -/
def QT : List (List ℕ) := (List.range 13).map fun k => Qrow k 13

/-- PHE for the partners `K` is violated:
`13|K| + 5|K|(|K|-1) < Q + Σ_{b ≠ b' ∈ K} Lr b b'`. -/
def kills (r : ℕ → ℕ) (K : Finset ℕ) : Bool :=
  decide (13 * K.card + 5 * (K.card * (K.card - 1)) <
    (QT.getD K.card []).getD (∑ b ∈ K, (5 - dE r b)) 0 + ∑ b ∈ K, ∑ b' ∈ K.erase b, Lr r b b')

/-- Candidate sets: subsets of the representatives with at most `6` elements. -/
def cands (r : ℕ → ℕ) : List (List ℕ) :=
  (List.range 7).flatMap fun n => ((List.range 12).filter fun b => r b = b).sublistsLen n

/-- The check for one configuration of slots. -/
def checkFun (r : ℕ → ℕ) : Bool :=
  decide (c2val r ≤ 186) || (cands r).any fun K => kills r K.toFinset

/-- Necessary conditions on a prefix `p` of the list `r 0, r 1, …`. -/
def ok (p : List ℕ) : Bool :=
  (List.range p.length).all fun i =>
    decide (p.getD i 0 ≤ i ∧ p.getD (p.getD i 0) 0 = p.getD i 0 ∧
      (∀ j < i, j / 3 = i / 3 → p.getD j 0 ≠ p.getD i 0) ∧
      (∑ u ∈ range (i + 1), if p.getD u 0 = p.getD i 0 then con u else 0) ≤ 5)

/-- `search n p` is `true` iff every extension of `p` by `n` values (the `i`-th value `≤ i`) all of
whose prefixes pass `ok` passes `checkFun`. -/
def search : ℕ → List ℕ → Bool
  | 0, p => !ok p || checkFun (fun i => p.getD i 0)
  | n + 1, p => !ok p || (List.range (p.length + 1)).all fun v => search n (p ++ [v])

/-- **The finite check** (`native_decide`). -/
theorem search_all : search 12 [] = true := by native_decide

lemma search_take (R : List ℕ) (hlen : R.length = 12) (hv : ∀ i (h : i < R.length), R[i] ≤ i)
    (hok : ∀ k ≤ 12, ok (R.take k) = true) :
    ∀ n k, k + n = 12 → search n (R.take k) = true → checkFun (fun i => R.getD i 0) = true := by
  intro n
  induction n with
  | zero =>
    intro k hk hs
    have hk' : k = 12 := by omega
    subst hk'
    have hR : R.take 12 = R := List.take_of_length_le (by omega)
    rw [hR] at hs
    simp only [search, Bool.or_eq_true, Bool.not_eq_true'] at hs
    rcases hs with h | h
    · have := hok 12 le_rfl; rw [hR] at this; simp [this] at h
    · exact h
  | succ n ih =>
    intro k hk hs
    have hk' : k < R.length := by omega
    simp only [search, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hs
    rcases hs with h | h
    · simp [hok k (by omega)] at h
    · have hlen' : (R.take k).length = k := by simp [List.length_take]; omega
      have h1 := h R[k] (by rw [hlen']; have := hv k hk'; omega)
      have : R.take k ++ [R[k]] = R.take (k + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
      rw [this] at h1
      exact ih (k + 1) (by omega) h1

lemma getD_map_range (r : ℕ → ℕ) {i : ℕ} (hi : i < 12) :
    ((List.range 12).map r).getD i 0 = r i := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma getD_take_map_range (r : ℕ → ℕ) {i k : ℕ} (hi : i < k) (hk : k ≤ 12) :
    (((List.range 12).map r).take k).getD i 0 = r i := by
  simp [List.getD_eq_getElem?_getD, hi, show i < 12 by omega]

/-- **Completeness.** Every slot configuration `r` (values `0` beyond `12`) with `r s ≤ s`,
`r (r s) = r s`, distinct values within a row and all `δ(ℰ, b) ≤ 5` passes `checkFun`. -/
theorem checkFun_of (r : ℕ → ℕ) (hz : ∀ i, 12 ≤ i → r i = 0) (hle : ∀ i < 12, r i ≤ i)
    (hid : ∀ i < 12, r (r i) = r i) (hrow : ∀ i < 12, ∀ j < i, j / 3 = i / 3 → r j ≠ r i)
    (hsum : ∀ b, dE r b ≤ 5) : checkFun r = true := by
  set R := (List.range 12).map r with hRdef
  have hR : (fun i => R.getD i 0) = r := by
    funext i
    rcases Nat.lt_or_ge i 12 with hi | hi
    · exact getD_map_range r hi
    · rw [hz i hi]; simp [hRdef, List.getD_eq_getElem?_getD, hi]
  have hlen : R.length = 12 := by simp [hRdef]
  have hok : ∀ k ≤ 12, ok (R.take k) = true := by
    intro k hk
    have hl : (R.take k).length = k := by simp [List.length_take, hlen]; omega
    simp only [ok, hl, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro i hi
    have hi12 : i < 12 := by omega
    rw [getD_take_map_range r hi hk]
    have hri : r i < k := by have := hle i hi12; omega
    rw [getD_take_map_range r hri hk]
    refine ⟨hle i hi12, hid i hi12, fun j hj hji => ?_, ?_⟩
    · rw [getD_take_map_range r (by omega) hk]; exact hrow i hi12 j hj hji
    · refine le_trans ?_ (hsum (r i))
      rw [show (∑ u ∈ range (i + 1), if (R.take k).getD u 0 = r i then con u else 0) =
          ∑ u ∈ range (i + 1), if r u = r i then con u else 0 from
        sum_congr rfl fun u hu => by
          rw [getD_take_map_range r (by simp at hu; omega) hk]]
      exact sum_le_sum_of_subset_of_nonneg (fun u hu => by simp only [mem_range] at hu ⊢; omega) fun _ _ _ => Nat.zero_le _
  have := search_take R hlen (fun i h => by
      simp only [hRdef, List.getElem_map, List.getElem_range]; exact hle i (by omega)) hok 12 0
    (by omega) (by simpa using search_all)
  rwa [hR] at this

end Order5Types
end Plane18
