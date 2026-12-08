import Plane18.Groups.Basic

/-!
# Lemma `lem:sylow` of `plane18-collineation-groups`

For a collineation group `G` of a plane of order `18`, `|G| = 3^a 5^b 7^c 19^d` with
`d ≤ 1`, `b ≤ 1`, `c ≤ 3`.

The plane is not modelled: `G` acts on a type `X` of `343` points, and the fixed-point counts of
Proposition `prop:fixed` enter as hypotheses (an element of order `19` fixes exactly one point,
of order `5` exactly `13` points, of order `7` no point).

The proof differs from the paper for `d` and `b`: instead of the action on the lines through the
fixed point (`d`), resp. `Aut PG(2,3) = PGL(3,3)` (`b`), a subgroup `S` of order `p²` is excluded
by counting.  If `S` is not cyclic, every non-identity element has order `p`, and Burnside's lemma
gives `p² ∣ 343 + (p² - 1) f`; if `S = ⟨g⟩` is cyclic, `S` acts freely on the points not fixed by
`g^p`, so `p² ∣ 343 - f`.  For `(p, f) = (19, 1)`: `703`, `342`; for `(5, 13)`: `655`, `330`.

* `no_sq_subgroup`: the general statement for `p`, `f`;
* `not_sq_dvd_of_fix`: hence `p² ∤ |G|`;
* `sylow19`, `sylow5`, `sylow7`: the three bounds of Lemma `lem:sylow`.
-/

open Finset MulAction
open scoped Classical

set_option linter.unusedSectionVars false

namespace Plane18

namespace Groups

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X]

/-- A group `S` of order `p²` acting on `X`, each of whose elements of order `p` fixes exactly
`f` points, satisfies `p² ∣ |X| + (p² - 1) f` (non-cyclic case) or `p² ∣ |X| - f` (cyclic case). -/
theorem no_sq_subgroup {S : Type*} [Group S] [Finite S] [MulAction S X] (p f : ℕ)
    [hp : Fact p.Prime] (hS : Nat.card S = p ^ 2)
    (hfix : ∀ g : S, orderOf g = p → (fixPts g : Finset X).card = f)
    (h1 : ¬ p ^ 2 ∣ Fintype.card X + (p ^ 2 - 1) * f)
    (h2 : ¬ p ^ 2 ∣ Fintype.card X - f) : False := by
  let _ : Fintype S := Fintype.ofFinite S
  have hp1 := hp.out.one_lt
  by_cases hcyc : IsCyclic S
  · -- cyclic case: `S = ⟨g⟩` acts freely outside `Fix(g^p)`
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hgo : orderOf g = p ^ 2 := by
      rw [← hS]; exact orderOf_eq_card_of_forall_mem_zpowers hg
    set h := g ^ p with hh_def
    have hho : orderOf h = p := by
      rw [hh_def, orderOf_pow_of_dvd hp.out.ne_zero (by rw [hgo]; exact dvd_pow_self p two_ne_zero),
        hgo, pow_two, Nat.mul_div_cancel _ hp.out.pos]
    have hhp : h ^ p = 1 := by rw [← hho]; exact pow_orderOf_eq_one h
    have hcomm : ∀ s : S, s * h = h * s := by
      intro s
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg s)
      rw [hh_def, ← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
    let Y : Finset X := univ.filter fun x => h • x ≠ x
    have hYc : Y.card = Fintype.card X - f := by
      rw [← hfix h hho, fixPts]
      show (univ.filter fun x => ¬ h • x = x).card = _
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_univ]
    have hYinv : ∀ s : S, ∀ y ∈ Y, s • y ∈ Y := by
      intro s y hy
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro h'
      apply hy
      rw [smul_smul, ← hcomm, ← smul_smul] at h'
      exact smul_left_cancel s h'
    have hfree : ∀ s : S, s ≠ 1 → ∀ y ∈ Y, s • y ≠ y := by
      intro s hs y hy hsy
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨m, hm⟩ := exists_pow_orderOf_eq_prime p hs (k := 2) (hS ▸ orderOf_dvd_natCard s)
      have hty : s ^ m • y = y := pow_smul_fixed hsy m
      obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.mp
        (mem_powers_iff_mem_zpowers.mpr (hg (s ^ m)))
      have htp : (s ^ m) ^ p = 1 := by rw [← hm]; exact pow_orderOf_eq_one _
      rw [← hk, ← pow_mul] at htp
      have hd := orderOf_dvd_of_pow_eq_one htp
      rw [hgo, pow_two] at hd
      obtain ⟨j, rfl⟩ : p ∣ k := Nat.dvd_of_mul_dvd_mul_right hp.out.pos hd
      have hj : ¬ p ∣ j := by
        rintro ⟨i, rfl⟩
        have : s ^ m = 1 := by
          rw [← hk, pow_mul, pow_mul, ← hh_def, hhp, one_pow]
        rw [this, orderOf_one] at hm
        exact hp.out.one_lt.ne hm
      rw [← hk, pow_mul, ← hh_def] at hty
      exact hy (fixed_of_pow_fixed p hhp hj hty)
    have hd := card_dvd_of_free Y hYinv hfree
    rw [hS, hYc] at hd
    exact h2 hd
  · -- non-cyclic case: every non-identity element has order `p`; Burnside
    have hord : ∀ s : S, s ≠ 1 → orderOf s = p := by
      intro s hs
      obtain ⟨i, hi, hsi⟩ := (Nat.dvd_prime_pow hp.out).mp (hS ▸ orderOf_dvd_natCard s)
      interval_cases i
      · exact absurd (orderOf_eq_one_iff.mp (by simpa using hsi)) hs
      · simpa using hsi
      · exact absurd (isCyclic_of_orderOf_eq_card s (by rw [hsi, hS])) hcyc
    have hSf : Fintype.card S = p ^ 2 := by rw [← Nat.card_eq_fintype_card, hS]
    have hB := card_dvd_sum_fixPts (G := S) (X := X)
    have hsum : ∑ s : S, (fixPts s : Finset X).card = Fintype.card X + (p ^ 2 - 1) * f := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : S))]
      have e1 : (fixPts (1 : S) : Finset X).card = Fintype.card X := by
        rw [fixPts, Finset.filter_true_of_mem (by simp), Finset.card_univ]
      have e2 : ∀ s ∈ (univ : Finset S).erase 1, (fixPts s : Finset X).card = f :=
        fun s hs => hfix s (hord s (Finset.ne_of_mem_erase hs))
      rw [e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hSf, smul_eq_mul]
    rw [hsum, hSf] at hB
    exact h1 hB

omit [Fintype X] in
/-- The fixed points of an element of a subgroup are those of the element of `G`. -/
lemma fixPts_coe [Fintype X] {H : Subgroup G} (s : H) :
    (fixPts s : Finset X) = fixPts (s : G) := by
  ext x; simp [mem_fixPts, Subgroup.smul_def]

/-- If every element of order `p` fixes exactly `f` points and neither `|X| + (p² - 1) f` nor
`|X| - f` is divisible by `p²`, then `p² ∤ |G|`. -/
theorem not_sq_dvd_of_fix [Finite G] (p f : ℕ) [Fact p.Prime]
    (hfix : ∀ g : G, orderOf g = p → (fixPts g : Finset X).card = f)
    (h1 : ¬ p ^ 2 ∣ Fintype.card X + (p ^ 2 - 1) * f)
    (h2 : ¬ p ^ 2 ∣ Fintype.card X - f) : ¬ p ^ 2 ∣ Nat.card G := by
  intro hd
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p hd
  refine no_sq_subgroup (S := H) (X := X) p f hH (fun s hs => ?_) h1 h2
  rw [fixPts_coe]
  exact hfix s (by rw [Subgroup.orderOf_coe]; exact hs)

/-- **Lemma `lem:sylow`, `d ≤ 1`.**  If every element of order `19` fixes exactly one of the `343`
points, then `19² ∤ |G|`. -/
theorem sylow19 [Finite G] (hX : Fintype.card X = 343)
    (hfix : ∀ g : G, orderOf g = 19 → (fixPts g : Finset X).card = 1) : ¬ 19 ^ 2 ∣ Nat.card G := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact not_sq_dvd_of_fix 19 1 hfix (by rw [hX]; norm_num) (by rw [hX]; norm_num)

/-- **Lemma `lem:sylow`, `b ≤ 1`.**  If every element of order `5` fixes exactly `13` of the `343`
points, then `5² ∤ |G|`. -/
theorem sylow5 [Finite G] (hX : Fintype.card X = 343)
    (hfix : ∀ g : G, orderOf g = 5 → (fixPts g : Finset X).card = 13) : ¬ 5 ^ 2 ∣ Nat.card G := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact not_sq_dvd_of_fix 5 13 hfix (by rw [hX]; norm_num) (by rw [hX]; norm_num)

/-- **Lemma `lem:sylow`, `c ≤ 3`.**  If no element of order `7` fixes a point of the `343`
points, then `7⁴ ∤ |G|` (a group of order `7⁴` would act freely). -/
theorem sylow7 [Finite G] (hX : Fintype.card X = 343)
    (hfix : ∀ g : G, orderOf g = 7 → ∀ x : X, g • x ≠ x) : ¬ 7 ^ 4 ∣ Nat.card G := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro hd
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 7 hd
  have hfree := free_of_prime (G := H) 7 hH (univ : Finset X) (fun s hs y _ => by
    rw [Subgroup.smul_def]
    exact hfix s (by rw [Subgroup.orderOf_coe]; exact hs) y)
  have hd' := card_dvd_of_free (G := H) (univ : Finset X) (fun _ _ _ => mem_univ _) hfree
  rw [hH, Finset.card_univ, hX] at hd'
  norm_num at hd'

/-- **Lemma `lem:sylow`** in terms of the factorization of `|G|`: `d ≤ 1`, `b ≤ 1`, `c ≤ 3`. -/
theorem lem_sylow [Finite G] (hX : Fintype.card X = 343)
    (h19 : ∀ g : G, orderOf g = 19 → (fixPts g : Finset X).card = 1)
    (h5 : ∀ g : G, orderOf g = 5 → (fixPts g : Finset X).card = 13)
    (h7 : ∀ g : G, orderOf g = 7 → ∀ x : X, g • x ≠ x) :
    (Nat.card G).factorization 19 ≤ 1 ∧ (Nat.card G).factorization 5 ≤ 1 ∧
      (Nat.card G).factorization 7 ≤ 3 := by
  have hG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact sylow19 hX h19 ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hG).mpr (by omega))
  · by_contra h
    exact sylow5 hX h5 ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hG).mpr (by omega))
  · by_contra h
    exact sylow7 hX h7 ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hG).mpr (by omega))

end Groups

end Plane18
