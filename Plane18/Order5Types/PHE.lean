import Plane18.Partial.Order5.Spec

/-!
# Order-5 collineations: Lemma PHE (pigeonhole relative to a word)

Working notes `code18/theory/o5RF/NOTES.md` §2 (Lemma PHE), setting of the paper
`plane18-collineation-groups/paper/main.tex`, subsection "Collineations of order 5".

Words are maps `f : E → L0 → Fin 3`, `a(j,k) = agree f j k` the number of coordinates where two
words agree.  Fix a word `e₀` and a set `K` of words, and let `z_L` be the number of words of `K`
that agree with `e₀` in the coordinate `L`; so `Σ_L z_L = Z := Σ_{j∈K} a(e₀,j)`.  In the coordinate
`L` the other `|K| - z_L` words of `K` use only two symbols, so the number of ordered pairs
(diagonal included) of words of `K` agreeing at `L` is at least
`hc |K| z_L = z_L² + ⌈w/2⌉² + ⌊w/2⌋²`, `w = |K| - z_L`.  Summing over the coordinates:

* `phe` : `Q_{|K|,|L0|}(Z) ≤ Σ_{j∈K} Σ_{k∈K} a(j,k)`,

where `Q_{k,c}(Z) = (Qrow k c).getD Z 0` is the minimum of `Σ hc k z_L` over `c`
coordinates with `Σ z_L = Z`
(dynamic programming, `Qrow_le`).  With (F2) (`a = 5 - δ` off the diagonal)
this is the inequality `Σ_{K-pairs} δ ≤ 5 C(|K|,2) - P(|K|,Z)` of the notes (ordered pairs here).

Only the alphabet size `3` is used; no property of the words.
-/

open Finset

namespace Plane18
namespace Order5Types

open Order5 (agree)

/-- Lower bound for the ordered agreeing pairs (diagonal included) of `k` words in one coordinate,
when `z` of them carry a given symbol: `z² + ⌈w/2⌉² + ⌊w/2⌋²`, `w = k - z`. -/
def hc (k z : ℕ) : ℕ := z ^ 2 + ((k - z + 1) / 2) ^ 2 + ((k - z) / 2) ^ 2

/-- `minUpTo g n = min_{i ≤ n} g i`. -/
def minUpTo (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | n + 1 => min (minUpTo g n) (g (n + 1))

lemma minUpTo_le (g : ℕ → ℕ) : ∀ n i, i ≤ n → minUpTo g n ≤ g i
  | 0, i, h => by rw [Nat.le_zero.mp h]; rfl
  | n + 1, i, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · exact (min_le_left _ _).trans (minUpTo_le g n i (by omega))
    · rw [show i = n + 1 by omega]; exact min_le_right _ _

/-- `Qrow k c`: the list (length `200`) whose entry `Z` is the minimum of `Σ hc k z_L` over `c`
coordinates with `z_L ≤ k`, `Σ z_L = Z` (dynamic programming over the coordinates; unreachable
`Z` get a large value, which is irrelevant; beyond the list `getD` gives `0`). -/
def Qrow (k : ℕ) : ℕ → List ℕ
  | 0 => (List.range 200).map fun Z => if Z = 0 then 0 else 1000000
  | c + 1 =>
    let prev := Qrow k c
    (List.range 200).map fun Z => minUpTo (fun z => hc k z + prev.getD (Z - z) 0) (min k Z)

lemma getD_map_range200 (g : ℕ → ℕ) {Z : ℕ} (h : Z < 200) :
    ((List.range 200).map g).getD Z 0 = g Z := by
  simp [List.getD_eq_getElem?_getD, h]

lemma getD_map_range200_ge (g : ℕ → ℕ) {Z : ℕ} (h : 200 ≤ Z) :
    ((List.range 200).map g).getD Z 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, h]

lemma Qrow_le {ι : Type*} (k : ℕ) (z : ι → ℕ) :
    ∀ S : Finset ι, (∀ i ∈ S, z i ≤ k) →
      (Qrow k S.card).getD (∑ i ∈ S, z i) 0 ≤ ∑ i ∈ S, hc k (z i) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp [Qrow]
  | insert a S ha ih =>
    intro hz
    rw [card_insert_of_notMem ha, sum_insert ha, sum_insert ha]
    rcases Nat.lt_or_ge (z a + ∑ i ∈ S, z i) 200 with h200 | h200
    · simp only [Qrow]
      rw [getD_map_range200 _ h200]
      have h1 : z a ≤ min k (z a + ∑ i ∈ S, z i) :=
        le_min (hz a (mem_insert_self a S)) (Nat.le_add_right _ _)
      refine (minUpTo_le _ _ _ h1).trans ?_
      simp only [Nat.add_sub_cancel_left]
      exact Nat.add_le_add_left (ih fun i hi => hz i (mem_insert_of_mem hi)) _
    · simp only [Qrow]
      rw [getD_map_range200_ge _ h200]
      exact Nat.zero_le _

/-- Two counts with sum `w` have squares summing to at least `⌈w/2⌉² + ⌊w/2⌋²`. -/
lemma two_sq_ge (a b : ℕ) : ((a + b + 1) / 2) ^ 2 + ((a + b) / 2) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases Nat.even_or_odd (a + b) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show (a + b + 1) / 2 = m by omega, show (a + b) / 2 = m by omega]
    have : (a : ℤ) + b = 2 * m := by exact_mod_cast (by omega : a + b = 2 * m)
    have h2 : ((m : ℤ) ^ 2 + m ^ 2) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast h2
  · rw [show (a + b + 1) / 2 = m + 1 by omega, show (a + b) / 2 = m by omega]
    have : (a : ℤ) + b = 2 * m + 1 := by exact_mod_cast (by omega : a + b = 2 * m + 1)
    have hne : (a : ℤ) - b ≠ 0 := by omega
    have h1 : 1 ≤ ((a : ℤ) - b) ^ 2 := by
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have h2 : (((m : ℤ) + 1) ^ 2 + m ^ 2) ≤ a ^ 2 + b ^ 2 := by nlinarith
    exact_mod_cast h2

/-- One coordinate: `hc (Σ n) (n y₀) ≤ Σ n²` for counts `n` of the three symbols. -/
lemma hc_le (n : Fin 3 → ℕ) (y0 : Fin 3) :
    hc (n 0 + n 1 + n 2) (n y0) ≤ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
  unfold hc
  fin_cases y0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have := two_sq_ge (n 1) (n 2)
    rw [show n 0 + n 1 + n 2 - n 0 = n 1 + n 2 by omega]; omega
  · have := two_sq_ge (n 0) (n 2)
    rw [show n 0 + n 1 + n 2 - n 1 = n 0 + n 2 by omega]; omega
  · have := two_sq_ge (n 0) (n 1)
    rw [show n 0 + n 1 + n 2 - n 2 = n 0 + n 1 by omega]; omega

variable {E L0 : Type*} [Fintype L0]

/-- `Σ_{j∈K} a(e₀,j) = Σ_L z_L`. -/
lemma sum_agree_left (f : E → L0 → Fin 3) (e0 : E) (K : Finset E) :
    ∑ j ∈ K, agree f e0 j = ∑ L, (K.filter fun j => f j L = f e0 L).card := by
  simp only [agree, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun L _ => sum_congr rfl fun j _ => ?_
  simp only [eq_comm]

/-- **Lemma PHE.** For a word `e₀` and a set `K` of words,
`Q_{|K|,|L0|}(Σ_{j∈K} a(e₀,j)) ≤ Σ_{j∈K} Σ_{k∈K} a(j,k)` (ordered pairs, diagonal included),
`Q_{k,c}(Z) = (Qrow k c).getD Z 0`. -/
theorem phe (f : E → L0 → Fin 3) (e0 : E) (K : Finset E) :
    (Qrow K.card (Fintype.card L0)).getD (∑ j ∈ K, agree f e0 j) 0 ≤
      ∑ j ∈ K, ∑ k ∈ K, agree f j k := by
  classical
  rw [Order5.sum_agree_eq, sum_agree_left, ← card_univ]
  refine (Qrow_le K.card (fun L => (K.filter fun j => f j L = f e0 L).card) univ
    fun L _ => card_filter_le _ _).trans ?_
  refine sum_le_sum fun L _ => ?_
  have hK := Order5.sum_fiber_card (fun e => f e L) K
  simp only [Fin.sum_univ_three] at hK ⊢
  have := hc_le (fun y => (K.filter fun e => f e L = y).card) (f e0 L)
  rwa [hK] at this

/-! ### Four words (the case `|K| = 3` of PHE, used in the hand proof of type 28) -/

lemma four_ind : ∀ a b c d : Fin 3, 1 ≤ (if a = b then 1 else 0) + (if a = c then 1 else 0) +
    (if a = d then 1 else 0) + (if b = c then 1 else 0) + (if b = d then 1 else 0) +
    (if c = d then 1 else 0) := by decide

/-- **Pigeonhole for four words** (no hypothesis on the words): the six pairs of four words agree
in at least `13` coordinates in total (in each coordinate two of the four symbols coincide). -/
theorem four_agree (hL : Fintype.card L0 = 13) (f : E → L0 → Fin 3) (e1 e2 e3 e4 : E) :
    13 ≤ agree f e1 e2 + agree f e1 e3 + agree f e1 e4 + agree f e2 e3 + agree f e2 e4 +
      agree f e3 e4 := by
  simp only [agree, card_filter, ← sum_add_distrib]
  calc 13 = ∑ _L : L0, 1 := by simp [hL]
    _ ≤ _ := sum_le_sum fun L _ => four_ind _ _ _ _

/-- The same with (F2): for four distinct words the six values `δ = 5 − a` sum to at most `17`.
This is the contradiction in the hand proof of type `28` (notes `o5RF` §3:
`δ(ℰ,t₁) = δ(ℰ,t₂) = 5`, `δ(ℰ,w) = 4` and `δ(t₁,w) + δ(t₂,w) ≥ 4` give `18`). -/
theorem four_delta (hL : Fintype.card L0 = 13) (f : E → L0 → Fin 3) (δ : E → E → ℕ)
    (F2 : ∀ e e', e ≠ e' → agree f e e' + δ e e' = 5) (e1 e2 e3 e4 : E) (h12 : e1 ≠ e2)
    (h13 : e1 ≠ e3) (h14 : e1 ≠ e4) (h23 : e2 ≠ e3) (h24 : e2 ≠ e4) (h34 : e3 ≠ e4) :
    δ e1 e2 + δ e1 e3 + δ e1 e4 + δ e2 e3 + δ e2 e4 + δ e3 e4 ≤ 17 := by
  have := four_agree hL f e1 e2 e3 e4
  have := F2 _ _ h12; have := F2 _ _ h13; have := F2 _ _ h14
  have := F2 _ _ h23; have := F2 _ _ h24; have := F2 _ _ h34
  omega

end Order5Types
end Plane18
