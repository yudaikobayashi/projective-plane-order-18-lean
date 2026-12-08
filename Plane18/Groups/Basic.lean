import Mathlib

/-!
# Group actions: counting lemmas for Sections 1–3 of `plane18-collineation-groups`

A finite group `G` acts on a finite type `X` (the points of the plane).  The plane-level facts
(fixed-point counts of elements of prime order, Proposition `prop:fixed`) enter the files of this
folder as hypotheses on this action; here are the general counting tools.

* `fixPts g`: the fixed points of `g`, as a `Finset`;
* `card_modEq_filter`: if `g ^ p = 1` (`p` prime) and `S` is `g`-invariant, then
  `|S| ≡ |Fix_S(g)| (mod p)`;
* `card_dvd_of_free`: a group acting without fixed points (except the identity) on an invariant
  set `Y` has order dividing `|Y|`;
* `card_dvd_sum_fixPts`: Burnside's lemma in the form `|G| ∣ ∑_g |Fix(g)|`;
* `exists_pow_orderOf_eq_prime`: a non-identity element of `p`-power order has a power of order
  `p`; `free_of_prime`: if no element of order `p` fixes a point of `Y`, no non-identity
  element of `p`-power order does;
* `fixed_of_pow_fixed`: `h ^ p = 1`, `p ∤ k` and `h ^ k • x = x` give `h • x = x`.
-/

open Finset MulAction
open scoped Classical

namespace Plane18

namespace Groups

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X]

set_option linter.unusedSectionVars false

/-- The fixed points of `g`. -/
noncomputable def fixPts (g : G) : Finset X := univ.filter fun x => g • x = x

omit [Fintype X] in
lemma pow_smul_fixed {g : G} {x : X} (h : g • x = x) (m : ℕ) : g ^ m • x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_smul, h, ih]

lemma mem_fixPts {g : G} {x : X} : x ∈ (fixPts g : Finset X) ↔ g • x = x := by
  simp [fixPts]

/-- If `g ^ p = 1` with `p` prime and `S` is `g`-invariant, then `|S| ≡ |Fix_S(g)| (mod p)`. -/
theorem card_modEq_filter (p : ℕ) [Fact p.Prime] (g : G) (hg : g ^ p = 1) (S : Finset X)
    (hS : ∀ x ∈ S, g • x ∈ S) : S.card ≡ (S.filter fun x => g • x = x).card [MOD p] := by
  let f : {x // x ∈ S} → {x // x ∈ S} := fun y => ⟨g • y.1, hS y.1 y.2⟩
  have hit : ∀ k : ℕ, ∀ y, (f^[k] y).1 = g ^ k • y.1 := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← ih]
  have hf : f^[p ^ 1] = id := by
    funext y
    apply Subtype.ext
    rw [pow_one, hit, hg, one_smul]
    rfl
  have h := Equiv.Perm.card_fixedPoints_modEq hf
  have hc : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
  have e : Fintype.card (Function.fixedPoints f) = (S.filter fun x => g • x = x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective (fun y => ⟨y.1.1, ?_⟩) ⟨?_, ?_⟩)
    · have hy := y.2
      simp only [Function.mem_fixedPoints, Function.IsFixedPt, f] at hy
      simp only [Finset.mem_filter]
      exact ⟨y.1.2, congrArg Subtype.val hy⟩
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_filter] at hx
      refine ⟨⟨⟨x, hx.1⟩, ?_⟩, rfl⟩
      simp only [Function.mem_fixedPoints, Function.IsFixedPt, f]
      exact Subtype.ext hx.2
  rw [hc, e] at h
  exact h

/-- **Burnside's lemma**, divisibility form: `|G| ∣ ∑_g |Fix(g)|`. -/
theorem card_dvd_sum_fixPts [Fintype G] :
    Fintype.card G ∣ ∑ g : G, (fixPts g : Finset X).card := by
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have e : ∀ g : G, Fintype.card (fixedBy X g) = (fixPts g : Finset X).card := by
    intro g
    rw [fixPts, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by intro x; simp [mem_fixedBy]))
  simp only [e] at h
  rw [h]
  exact Dvd.intro_left _ rfl

/-- A group acting on an invariant set `Y` such that no non-identity element fixes a point of
`Y` has order dividing `|Y|`. -/
theorem card_dvd_of_free [Finite G] (Y : Finset X) (hY : ∀ g : G, ∀ y ∈ Y, g • y ∈ Y)
    (hfree : ∀ g : G, g ≠ 1 → ∀ y ∈ Y, g • y ≠ y) : Nat.card G ∣ Y.card := by
  let _ : Fintype G := Fintype.ofFinite G
  let Y' : SubMulAction G X := { carrier := (Y : Set X), smul_mem' := fun g y hy => hY g y hy }
  have h := card_dvd_sum_fixPts (G := G) (X := Y')
  have e : ∀ g : G, (fixPts g : Finset Y').card = if g = 1 then Y.card else 0 := by
    intro g
    split_ifs with hg
    · subst hg
      have : (fixPts (1 : G) : Finset Y') = univ := by ext; simp [mem_fixPts]
      rw [this, Finset.card_univ, ← Fintype.card_coe Y]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Iff.rfl))
    · rw [Finset.card_eq_zero]
      ext ⟨y, hy⟩
      simp only [mem_fixPts, Finset.notMem_empty, iff_false]
      intro h'
      exact hfree g hg y hy (congrArg Subtype.val h')
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rwa [Nat.card_eq_fintype_card]

/-- A non-identity element of `p`-power order has a power of order `p`. -/
theorem exists_pow_orderOf_eq_prime (p : ℕ) [hp : Fact p.Prime] {g : G} (hg : g ≠ 1)
    {k : ℕ} (hk : orderOf g ∣ p ^ k) : ∃ m : ℕ, orderOf (g ^ m) = p := by
  obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow hp.out).mp hk
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hg (orderOf_eq_one_iff.mp (by simpa using hgi))
  have hpd : p ∣ orderOf g := by
    rw [hgi]; exact dvd_pow_self p hi0
  exact ⟨orderOf g / p, orderOf_pow_orderOf_div (by rw [hgi]; exact pow_ne_zero _ hp.out.ne_zero) hpd⟩

/-- In a `p`-group, if no element of order `p` fixes a point of `Y`, no non-identity element
does. -/
theorem free_of_prime [Finite G] (p : ℕ) [Fact p.Prime] {k : ℕ} (hG : Nat.card G = p ^ k)
    (Y : Finset X) (h : ∀ g : G, orderOf g = p → ∀ y ∈ Y, g • y ≠ y) :
    ∀ g : G, g ≠ 1 → ∀ y ∈ Y, g • y ≠ y := by
  intro g hg y hy hgy
  obtain ⟨m, hm⟩ := exists_pow_orderOf_eq_prime p hg (hG ▸ orderOf_dvd_natCard g)
  exact h _ hm y hy (pow_smul_fixed hgy m)

omit [Fintype X] in
/-- `h ^ p = 1`, `p` prime, `p ∤ k` and `h ^ k • x = x` give `h • x = x`. -/
theorem fixed_of_pow_fixed (p : ℕ) [hp : Fact p.Prime] {h : G} (hh : h ^ p = 1) {k : ℕ}
    (hk : ¬ p ∣ k) {x : X} (hx : h ^ k • x = x) : h • x = x := by
  have hcop : Nat.Coprime k p := (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hk)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.out.one_lt
  have : h = (h ^ k) ^ m := by
    rw [← pow_mul, pow_eq_pow_mod (k * m) hh, hm, pow_one]
  rw [this]
  exact pow_smul_fixed hx m

end Groups

end Plane18
