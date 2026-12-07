import Plane18.Collineation
import Plane18.SmallWords.OddSet
import Plane18.FixedStructure

/-!
# Invariant point sets: Propositions `nosub19` and `odd7` of the paper

Section 10 of `paper/main.tex` (`sec:lim:prop`).

* `card_invariant_modEq`: if `σ^p = 1` (`p` prime) and the point set `T` is `σ`-invariant, then
  `|T| ≡ #(fixed points in T) (mod p)`.
* `card_mul_choose_le`: if every line of a set `T` of lines meets a point set `O` in at least `a`
  points, then `|T| · C(a,2) ≤ C(|O|,2)` (two points lie on one line only).
* **Proposition `nosub19`.**
  - `no_invariant_subplane_19`: a collineation of order `19` of a plane of order `18` with at
    most one fixed point leaves no proper subplane of order `m ≥ 2` invariant.  Bruck's theorem
    (quoted fact (R:Bruck) of the paper) enters as the hypothesis `BruckProperty`.
  - `entry_le_four`: if `19` lines each meet a set of `19` points in at least `a` points, then
    `a ≤ 4` (`19 · C(5,2) = 190 > 171 = C(19,2)`).  Applied to an orbit `O_k` of points and an
    orbit `L_j` of lines of `σ`, this is `K_kj ≤ 4`.
* **Proposition `odd7`.** `odd_type_invariant_ge_35`: a set of odd type invariant under a
  collineation `τ` with `τ^7 = 1` and no fixed point, in a plane of order `18`, has at least `35`
  points.  Bruen's theorem on blocking sets enters as the hypothesis `BruenProperty`.
-/

open Finset
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n)

/-- **Bruck's theorem** (quoted fact): a proper subplane of order `m ≥ 2` of a plane of order `n`
has `n = m²` or `n ≥ m² + m`. -/
def BruckProperty : Prop :=
  ∀ (T : Finset P) (m : ℕ), pl.IsSubplane T m → 2 ≤ m → m < n → n = m ^ 2 ∨ m ^ 2 + m ≤ n

/-- **Bruen's theorem** (quoted fact): a blocking set (meeting every line) containing no line has
at least `n + √n + 1` points. -/
def BruenProperty : Prop :=
  ∀ T : Finset P, (∀ ℓ : L, 0 < pl.meet T ℓ) → (∀ ℓ : L, ∃ x, pl.inc x ℓ ∧ x ∉ T) →
    (n : ℝ) + Real.sqrt n + 1 ≤ T.card

/-- If every line of `T` meets `O` in at least `a` points, then `|T| · C(a,2) ≤ C(|O|,2)`. -/
theorem card_mul_choose_le (O : Finset P) (T : Finset L) (a : ℕ)
    (h : ∀ ℓ ∈ T, a ≤ pl.meet O ℓ) : T.card * a.choose 2 ≤ O.card.choose 2 := by
  let F : L → Finset (Finset P) := fun ℓ => (O.filter fun x => pl.inc x ℓ).powersetCard 2
  have hdisj : (T : Set L).PairwiseDisjoint F := by
    intro ℓ _ ℓ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs hs'
    simp only [F, Finset.mem_powersetCard] at hs hs'
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
    have hx : x ∈ ({x, y} : Finset P) := by simp
    have hy : y ∈ ({x, y} : Finset P) := by simp
    have h1 := hs.1 hx; have h2 := hs.1 hy; have h3 := hs'.1 hx; have h4 := hs'.1 hy
    simp only [Finset.mem_filter] at h1 h2 h3 h4
    exact hne (line_eq_of_two_points pl hxy h1.2 h2.2 h3.2 h4.2)
  have hsub : T.biUnion F ⊆ O.powersetCard 2 := by
    intro s hs
    simp only [Finset.mem_biUnion, F, Finset.mem_powersetCard] at hs ⊢
    obtain ⟨ℓ, _, hs1, hs2⟩ := hs
    exact ⟨hs1.trans (Finset.filter_subset _ _), hs2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_powersetCard] at hcard
  refine le_trans ?_ hcard
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_choose 2 (h ℓ hℓ)

/-- **Proposition `nosub19`, second part.** `19` lines each meeting a `19`-set in `≥ a` points
force `a ≤ 4`. -/
theorem entry_le_four (O : Finset P) (T : Finset L) (hO : O.card = 19) (hT : T.card = 19)
    (a : ℕ) (h : ∀ ℓ ∈ T, a ≤ pl.meet O ℓ) : a ≤ 4 := by
  have key := pl.card_mul_choose_le O T a h
  rw [hO, hT] at key
  by_contra ha
  have h5 : Nat.choose 5 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (by omega)
  have : (Nat.choose 19 2) = 171 := by decide
  have : (Nat.choose 5 2) = 10 := by decide
  omega

end ProjectivePlane

namespace Collineation

variable {pl : ProjectivePlane P L n} (σ : Collineation pl)

/-- A `σ`-invariant point set (`σ T ⊆ T`) satisfies `σ x ∈ T ↔ x ∈ T`. -/
lemma mem_iff_of_invariant (T : Finset P) (hT : ∀ x ∈ T, σ.toP x ∈ T) (x : P) :
    σ.toP x ∈ T ↔ x ∈ T := by
  have himg : T.image σ.toP = T :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hT z hz)
      (by rw [Finset.card_image_of_injective _ σ.toP.injective])
  constructor
  · intro h
    rw [← himg] at h
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp h
    rwa [← σ.toP.injective hzx]
  · exact hT x

/-- An invariant point set has `|T| ≡ #(fixed points in T) (mod p)`. -/
theorem card_invariant_modEq (p : ℕ) [Fact p.Prime] (hσ : σ.toP ^ p = 1) (T : Finset P)
    (hT : ∀ x ∈ T, σ.toP x ∈ T) :
    T.card ≡ (T.filter fun x => σ.toP x = x).card [MOD p] := by
  let τ : Equiv.Perm {x // x ∈ T} :=
    (σ.toP).subtypePerm (fun x => σ.mem_iff_of_invariant T hT x)
  have hτ : τ ^ p = 1 := by
    ext ⟨x, hx⟩
    have := congrArg (fun g : Equiv.Perm P => g x) hσ
    simpa [τ, Equiv.Perm.subtypePerm_pow] using this
  have h := Equiv.Perm.card_fixedPoints_modEq (f := τ) (p := p) (n := 1) (by
    have : (τ : {x // x ∈ T} → {x // x ∈ T})^[p] = id := by
      have := congrArg (fun g : Equiv.Perm {x // x ∈ T} => (g : _ → _)) hτ
      simpa [Equiv.Perm.coe_pow] using this
    simpa using this)
  have hc : Fintype.card {x // x ∈ T} = T.card := Fintype.card_coe T
  have e : Fintype.card (Function.fixedPoints τ) = (T.filter fun x => σ.toP x = x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective (fun y => ⟨y.1.1, ?_⟩) ⟨?_, ?_⟩)
    · have hy := y.2
      simp only [τ] at hy
      simp only [Finset.mem_filter]
      exact ⟨y.1.2, congrArg Subtype.val hy⟩
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_filter] at hx
      refine ⟨⟨⟨x, hx.1⟩, ?_⟩, rfl⟩
      simp only [τ]
      exact Subtype.ext hx.2
  rw [hc, e] at h
  exact h

/-- **Proposition `nosub19`, first part.** A collineation `σ` with `σ^19 = 1` and at most one
fixed point, of a plane of order `18` satisfying Bruck's theorem, leaves no proper subplane of
order `m ≥ 2` invariant. -/
theorem no_invariant_subplane_19 (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσ : σ.toP ^ 19 = 1) (hfix : σ.fixedPts.card ≤ 1) (hBruck : pl.BruckProperty)
    (T : Finset P) (m : ℕ) (hS : pl.IsSubplane T m) (hm : 2 ≤ m) (hmn : m < 18)
    (hinv : ∀ x ∈ T, σ.toP x ∈ T) : False := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hmod := σ.card_invariant_modEq 19 hσ T hinv
  have hk : (T.filter fun x => σ.toP x = x).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) hfix
    intro x hx
    simp only [Finset.mem_filter] at hx
    simp [fixedPts, hx.2]
  have hm3 : m ≤ 3 := by
    rcases hBruck T m hS hm hmn with h | h
    · have : m ≤ 4 := by nlinarith
      interval_cases m <;> omega
    · nlinarith
  rw [hS.card] at hmod
  unfold Nat.ModEq at hmod
  interval_cases m <;> omega

/-- **Proposition `odd7`.** In a plane of order `18` satisfying Bruen's theorem, a set of odd type
invariant under a fixed-point-free collineation `τ` with `τ^7 = 1` has at least `35` points. -/
theorem odd_type_invariant_ge_35 (pl : ProjectivePlane P L 18) (τ : Collineation pl)
    (hτ : τ.toP ^ 7 = 1) (hfix : τ.fixedPts = ∅) (hBruen : pl.BruenProperty)
    (S : Finset P) (hS : pl.IsOddSet S) (hinv : ∀ x ∈ S, τ.toP x ∈ S) : 35 ≤ S.card := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  -- `|S| ≡ 0 (mod 7)`
  have h7 : S.card % 7 = 0 := by
    have hmod := τ.card_invariant_modEq 7 hτ S hinv
    have : (S.filter fun x => τ.toP x = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      have : x ∈ τ.fixedPts := by simp [fixedPts, hx]
      rw [hfix] at this
      simp at this
    rw [this] at hmod
    simpa [Nat.ModEq] using hmod
  -- `|S|` is odd and `|S| ≥ 19`
  have hodd_ge : S.card % 2 = 1 ∧ 19 ≤ S.card := by
    by_cases hall : ∃ x, x ∉ S
    · obtain ⟨x, hx⟩ := hall
      have hs := pl.sum_meet_pencil S x
      rw [if_neg hx, add_zero] at hs
      constructor
      · rw [← hs, Finset.sum_nat_mod]
        have : ∀ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ), pl.meet S ℓ % 2 = 1 :=
          fun ℓ _ => Nat.odd_iff.mp (hS ℓ)
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one,
          pl.card_through x]
      · rw [← hs]
        have : ∀ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ), 1 ≤ pl.meet S ℓ :=
          fun ℓ _ => (hS ℓ).pos
        have h1 := Finset.card_nsmul_le_sum _ _ 1 this
        rw [pl.card_through x, smul_eq_mul, mul_one] at h1
        exact h1
    · push_neg at hall
      have : S = univ := Finset.eq_univ_of_forall hall
      rw [this, Finset.card_univ, pl.card_points]
      norm_num
  obtain ⟨hodd, hge⟩ := hodd_ge
  by_contra hlt
  have h21 : S.card = 21 := by omega
  by_cases hline : ∃ ℓ : L, ∀ x, pl.inc x ℓ → x ∈ S
  · -- `S` contains a line `ℓ`: the two points of `S` off `ℓ` give a line meeting `S` in `2` points
    obtain ⟨ℓ, hℓ⟩ := hline
    have hon : (S.filter fun x => pl.inc x ℓ).card = 19 := by
      have : (S.filter fun x => pl.inc x ℓ) = univ.filter fun x => pl.inc x ℓ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hℓ x h, h⟩⟩
      rw [this, pl.card_on_line ℓ]
    have hoff : (S.filter fun x => ¬ pl.inc x ℓ).card = 2 := by
      have := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => pl.inc x ℓ)
      omega
    obtain ⟨y, z, hyz, hyzS⟩ := Finset.card_eq_two.mp hoff
    have hymem : y ∈ S.filter fun x => ¬ pl.inc x ℓ := by rw [hyzS]; simp
    have hzmem : z ∈ S.filter fun x => ¬ pl.inc x ℓ := by rw [hyzS]; simp
    simp only [Finset.mem_filter] at hymem hzmem
    -- a line `m` through `y`, not through `z`
    obtain ⟨m, hym, hzm⟩ : ∃ m : L, pl.inc y m ∧ ¬ pl.inc z m := by
      by_contra hno
      push_neg at hno
      have h1 := pl.card_lines_through y z
      rw [if_neg hyz] at h1
      have : (univ.filter fun k => pl.inc y k ∧ pl.inc z k) = univ.filter fun k => pl.inc y k := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, hno k h⟩⟩
      rw [this, pl.card_through y] at h1
      omega
    have hlm : ℓ ≠ m := by rintro rfl; exact hymem.2 hym
    obtain ⟨u, ⟨huℓ, hum⟩, huniq⟩ := pl.point_on ℓ m hlm
    have huy : u ≠ y := by rintro rfl; exact hymem.2 huℓ
    have hmeet : S.filter (fun x => pl.inc x m) = {u, y} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, hwm⟩
        by_cases hwℓ : pl.inc w ℓ
        · exact Or.inl (huniq w ⟨hwℓ, hwm⟩)
        · have : w ∈ S.filter fun x => ¬ pl.inc x ℓ := by simp [hwS, hwℓ]
          rw [hyzS] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact Or.inr h
          · subst h; exact absurd hwm hzm
      · rintro (rfl | rfl)
        · exact ⟨hℓ _ huℓ, hum⟩
        · exact ⟨hymem.1, hym⟩
    have hc := hS m
    rw [ProjectivePlane.meet, hmeet, Finset.card_pair huy] at hc
    exact absurd hc (by decide)
  · -- `S` is a non-trivial blocking set of `21` points, contrary to Bruen
    push_neg at hline
    have hb := hBruen S (fun ℓ => (hS ℓ).pos) hline
    rw [h21] at hb
    have : (2 : ℝ) < Real.sqrt 18 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    push_cast at hb
    linarith

end Collineation

end Plane18
