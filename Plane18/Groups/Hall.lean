import Plane18.Groups.Sylow

/-!
# Lemma `lem:hall` and Theorem `thm:order` of `plane18-collineation-groups`

Lemma `lem:hall`: a collineation group of a plane of order `18` has no subgroup of order
`5 · 7^c`, `5 · 19` or `7^c · 19` (`c ≥ 1`); a Hall `{5,7}`-, `{5,19}`- or `{7,19}`-subgroup is
a group of prime power order.

As in `Sylow.lean`, `G` acts on a type `X` of `343` points and the fixed-point counts of
Proposition `prop:fixed` are hypotheses.  Gordon's theorem (no abelian group acts regularly on the
points) enters as the hypothesis `hGordon`.

The group-theoretic part differs from the paper.  In all three cases the Sylow `q`-subgroup `P`
(`q = 5, 19, 19`) has order `q` and `gcd(|H|, q - 1) = 1`, so `N(P) = C(P)`
(`normalizer_le_centralizer_of_coprime`), and Burnside's transfer theorem (Mathlib
`MonoidHom.ker_transferSylow_isComplement'`) gives a normal complement `K`, of order `r^c`.  An
element `σ` of order `q` acts on `K` by conjugation; a non-trivial fixed point would give an element
of order `q r`, so `r^c ≡ 1 (mod q)` (`hall_core`).  This excludes `5 · 7^c` (`7^c ≢ 1 mod 5`),
`5 · 19` (`5 ≢ 1 mod 19`), and `7^c · 19` for `c = 1, 2`.  For `c = 3`, `σ` acts on the centre
`Z(K)` with only the fixed point `1`, so `|Z(K)| ≡ 1 (mod 19)`, `|Z(K)| = 343` and `K` is abelian
(this replaces the list of automorphism groups of the groups of order `7³`); `K` acts freely on
the `343` points, contradicting Gordon's theorem.

* `card_modEq_one_of_conj`: counting under conjugation by an element of prime order;
* `normalizer_le_centralizer_of_coprime`, `hall_core`, `abelian_of_fpf_343`: group theory;
* `no_order_95`, `no_order_35`, `no_order_133`: no elements of these orders;
* `hall_5_19`, `hall_5_7`, `hall_7_19`: Lemma `lem:hall`;
* `thm_order`: Theorem `thm:order`, with the existence of Hall subgroups (Feit–Thompson and
  Hall's theorem) and `|G| = 3^a 5^b 7^c 19^d` (Proposition `prop:fixed`(a)) as hypotheses.
-/

open Finset MulAction Subgroup
open scoped Classical

set_option linter.unusedSectionVars false

namespace Plane18

namespace Groups

/-! ## Group theory -/

section Core

variable {H : Type*} [Group H] [Finite H]

/-- Conjugation by `σ` with `σ ^ q = 1` (`q` prime) on a `σ`-invariant subgroup `A` whose only
element commuting with `σ` is `1`: `|A| ≡ 1 (mod q)`. -/
theorem card_modEq_one_of_conj (q : ℕ) [Fact q.Prime] (σ : H) (hσ : σ ^ q = 1) (A : Subgroup H)
    (hinv : ∀ a ∈ A, σ * a * σ⁻¹ ∈ A) (hfix : ∀ a ∈ A, σ * a = a * σ → a = 1) :
    Nat.card A ≡ 1 [MOD q] := by
  let _ : Fintype H := Fintype.ofFinite H
  let S : Finset H := univ.filter fun a => a ∈ A
  have h := card_modEq_filter (G := ConjAct H) (X := H) q (ConjAct.toConjAct σ)
    (by rw [← map_pow, hσ, map_one]) S (by
      intro a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct] at ha ⊢
      exact hinv a ha)
  have hS : S.card = Nat.card A := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by simp [S]))
  have hF : (S.filter fun a => ConjAct.toConjAct σ • a = a) = {1} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    have hmem : a ∈ S ↔ a ∈ A := by simp [S]
    rw [hmem]
    constructor
    · rintro ⟨ha, h'⟩
      apply hfix a ha
      calc σ * a = σ * a * σ⁻¹ * σ := by group
        _ = a * σ := by rw [h']
    · rintro rfl
      exact ⟨A.one_mem, by group⟩
  rw [hS, hF, Finset.card_singleton] at h
  exact h

/-- A Sylow `q`-subgroup of order `q` with `gcd(|H|, q - 1) = 1` is central in its normalizer. -/
theorem normalizer_le_centralizer_of_coprime {q : ℕ} [hq : Fact q.Prime] (P : Sylow q H)
    (hPq : Nat.card P = q) (hcop : Nat.Coprime (Nat.card H) (q - 1)) :
    normalizer (P : Subgroup H) ≤ centralizer (P : Set H) := by
  have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  rw [Subgroup.normalizerMonoidHom_ker, ← index, ← relIndex] at key
  refine relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes ?_ dvd_rfl key)
  have : IsCyclic P := isCyclic_of_prime_card hPq
  rw [IsCyclic.card_mulAut, hPq, Nat.totient_prime hq.out]
  apply Nat.Coprime.coprime_dvd_left (relIndex_dvd_card ..)
  apply Nat.Coprime.coprime_dvd_left (card_subgroup_dvd_card _)
  exact hcop

/-- **Core of Lemma `lem:hall`.**  `|H| = q r^c` with `q ≠ r` primes, `gcd(|H|, q - 1) = 1` and no
element of order `q r`: the Sylow `q`-subgroup has a normal complement `K` of order `r^c`, an element
`σ` of order `q` commutes with no non-identity element of `K`, and `r^c ≡ 1 (mod q)`. -/
theorem hall_core {q r c : ℕ} [hq : Fact q.Prime] [hr : Fact r.Prime] (hqr : q ≠ r)
    (hH : Nat.card H = q * r ^ c) (hcop : Nat.Coprime (Nat.card H) (q - 1))
    (hno : ∀ x : H, orderOf x ≠ q * r) :
    ∃ (K : Subgroup H) (σ : H), K.Normal ∧ Nat.card K = r ^ c ∧ orderOf σ = q ∧
      (∀ k ∈ K, σ * k = k * σ → k = 1) ∧ r ^ c ≡ 1 [MOD q] := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q H))
  have hPq : Nat.card P = q := by
    rw [P.card_eq_multiplicity, hH, Nat.factorization_mul hq.out.ne_zero
      (pow_ne_zero _ hr.out.ne_zero), Finsupp.add_apply, Nat.Prime.factorization_self hq.out,
      Nat.factorization_pow, Finsupp.smul_apply, hr.out.factorization,
      Finsupp.single_eq_of_ne hqr, smul_zero, add_zero, pow_one]
  have hP := normalizer_le_centralizer_of_coprime P hPq hcop
  set K := (MonoidHom.transferSylow P hP).ker with hK_def
  have hc := MonoidHom.ker_transferSylow_isComplement' P hP
  have hKc : Nat.card K = r ^ c := by
    have := hc.card_mul_card
    rw [hPq, hH, mul_comm q] at this
    exact Nat.eq_of_mul_eq_mul_right hq.out.pos this
  have hKn : K.Normal := MonoidHom.normal_ker _
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) q (by rw [hPq])
  set σ : H := (x : H) with hσ_def
  have hσo : orderOf σ = q := by rw [hσ_def, Subgroup.orderOf_coe, hx]
  have hfix : ∀ k ∈ K, σ * k = k * σ → k = 1 := by
    intro k hk hcomm
    by_contra hk1
    have hk1' : (⟨k, hk⟩ : K) ≠ 1 := fun h => hk1 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := exists_pow_orderOf_eq_prime r hk1' (k := c)
      (hKc ▸ orderOf_dvd_natCard _)
    rw [← Subgroup.orderOf_coe] at hm
    push_cast at hm
    have hcm : Commute σ (k ^ m) := (Commute.pow_right hcomm m)
    have := hcm.orderOf_mul_eq_mul_orderOf_of_coprime (by
      rw [hσo, hm]; exact (Nat.coprime_primes hq.out hr.out).mpr hqr)
    rw [hσo, hm] at this
    exact hno _ this
  refine ⟨K, σ, hKn, hKc, hσo, hfix, ?_⟩
  have := card_modEq_one_of_conj q σ (by rw [← hσo]; exact pow_orderOf_eq_one σ) K
    (fun a ha => hKn.conj_mem a ha σ) hfix
  rwa [hKc] at this

/-- A normal subgroup `K` of order `7³` on which an element `σ` with `σ ^ 19 = 1` acts by
conjugation with `1` as its only fixed point is abelian: `σ` acts on the centre `Z(K)` with only the
fixed point `1`, so `|Z(K)| ≡ 1 (mod 19)`, and `7, 49 ≢ 1`. -/
theorem abelian_of_fpf_343 (K : Subgroup H) (hKn : K.Normal) (hK : Nat.card K = 7 ^ 3) (σ : H)
    (hσ : σ ^ 19 = 1) (hfix : ∀ k ∈ K, σ * k = k * σ → k = 1) :
    ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let Z : Subgroup H := (center K).map K.subtype
  have hZK : ∀ z ∈ Z, z ∈ K := by
    rintro _ ⟨w, -, rfl⟩; exact w.2
  have hZc : Nat.card Z = Nat.card (center K) :=
    Subgroup.card_map_of_injective K.subtype_injective
  have hinv : ∀ z ∈ Z, σ * z * σ⁻¹ ∈ Z := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨σ * w * σ⁻¹, hKn.conj_mem _ w.2 σ⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff] at hw ⊢
    intro g
    have hg' : σ⁻¹ * (g : H) * σ ∈ K := by
      have := hKn.conj_mem _ g.2 σ⁻¹
      rwa [inv_inv] at this
    have := congrArg Subtype.val (hw ⟨_, hg'⟩)
    simp only [Subgroup.coe_mul] at this
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    calc (g : H) * (σ * w * σ⁻¹) = σ * ((σ⁻¹ * g * σ) * w) * σ⁻¹ := by group
      _ = σ * (w * (σ⁻¹ * g * σ)) * σ⁻¹ := by rw [this]
      _ = σ * w * σ⁻¹ * g := by group
  have hmod := card_modEq_one_of_conj 19 σ hσ Z hinv (fun z hz => hfix z (hZK z hz))
  obtain ⟨j, hj0, hj⟩ := IsPGroup.card_center_eq_prime_pow hK (by norm_num)
  have hjle : j ≤ 3 := by
    have hd := Subgroup.card_subgroup_dvd_card (center K)
    rw [hj, hK] at hd
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd
  rw [hZc, hj] at hmod
  have hj3 : j = 3 := by
    interval_cases j <;> simp_all [Nat.ModEq]
  have htop : center K = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [hj, hj3, hK]
  intro a ha b hb
  have hmem : (⟨a, ha⟩ : K) ∈ center K := htop ▸ Subgroup.mem_top _
  have := congrArg Subtype.val ((Subgroup.mem_center_iff.mp hmem) ⟨b, hb⟩)
  exact this.symm

end Core

/-! ## The action on the points -/

section Action

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] [Fintype X]

/-- For `x` of order `p q` (`p`, `q` prime): `x^q` has order `p`, `x^p` has order `q`, and `x^p`
permutes the fixed points of `x^q`, so `|Fix(x^q)| ≡ |Fix(x^q) ∩ Fix(x^p)| (mod q)`. -/
theorem mixed_modEq (x : G) {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hx : orderOf x = p * q) :
    orderOf (x ^ q) = p ∧ orderOf (x ^ p) = q ∧
      (fixPts (x ^ q) : Finset X).card ≡
        ((fixPts (x ^ q) : Finset X).filter fun y => x ^ p • y = y).card [MOD q] := by
  have hpos : p * q ≠ 0 := mul_ne_zero hp.out.ne_zero hq.out.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [orderOf_pow_of_dvd hq.out.ne_zero (by rw [hx]; exact dvd_mul_left q p), hx,
      Nat.mul_div_cancel _ hq.out.pos]
  · rw [orderOf_pow_of_dvd hp.out.ne_zero (by rw [hx]; exact dvd_mul_right p q), hx,
      Nat.mul_div_cancel_left _ hp.out.pos]
  · refine card_modEq_filter q (x ^ p) (by rw [← pow_mul, ← hx, pow_orderOf_eq_one]) _ ?_
    intro y hy
    rw [mem_fixPts] at hy ⊢
    rw [smul_smul, ← pow_add, add_comm, pow_add, mul_smul, hy]

/-- **Lemma `lem:hall`**, first step: no element of order `95`. -/
theorem no_order_95 (h19 : ∀ g : G, orderOf g = 19 → (fixPts g : Finset X).card = 1)
    (h5 : ∀ g : G, orderOf g = 5 → (fixPts g : Finset X).card = 13) (x : G) :
    orderOf x ≠ 95 := by
  intro hx
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ho5, ho19, hmod⟩ := mixed_modEq (X := X) x (p := 5) (q := 19) (by rw [hx])
  rw [h5 _ ho5] at hmod
  have hle : ((fixPts (x ^ 19) : Finset X).filter fun y => x ^ 5 • y = y).card ≤ 1 := by
    rw [← h19 _ ho19]
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_filter] at hy
    exact mem_fixPts.mpr hy.2
  interval_cases h : ((fixPts (x ^ 19) : Finset X).filter fun y => x ^ 5 • y = y).card <;>
    simp_all [Nat.ModEq]

/-- **Lemma `lem:hall`**, first step: no element of order `35`. -/
theorem no_order_35 (h5 : ∀ g : G, orderOf g = 5 → (fixPts g : Finset X).card = 13)
    (h7 : ∀ g : G, orderOf g = 7 → ∀ x : X, g • x ≠ x) (x : G) : orderOf x ≠ 35 := by
  intro hx
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ho5, ho7, hmod⟩ := mixed_modEq (X := X) x (p := 5) (q := 7) (by rw [hx])
  rw [h5 _ ho5, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    (fun y _ => h7 _ ho7 y))] at hmod
  simp [Nat.ModEq] at hmod

/-- **Lemma `lem:hall`**, first step: no element of order `133`. -/
theorem no_order_133 (h19 : ∀ g : G, orderOf g = 19 → (fixPts g : Finset X).card = 1)
    (h7 : ∀ g : G, orderOf g = 7 → ∀ x : X, g • x ≠ x) (x : G) : orderOf x ≠ 133 := by
  intro hx
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨ho19, ho7, hmod⟩ := mixed_modEq (X := X) x (p := 19) (q := 7) (by rw [hx])
  rw [h19 _ ho19, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    (fun y _ => h7 _ ho7 y))] at hmod
  simp [Nat.ModEq] at hmod

/-- Exponents of a subgroup of order `p^b q^c` are bounded by those excluded for `G`. -/
lemma exp_le {p e : ℕ} (hG : ¬ p ^ (e + 1) ∣ Nat.card G) (H : Subgroup G)
    {b m : ℕ} (hH : Nat.card H = p ^ b * m) : b ≤ e := by
  by_contra hb
  apply hG
  refine dvd_trans ?_ (Subgroup.card_subgroup_dvd_card H)
  rw [hH]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) m

/-- **Lemma `lem:hall`, `{5,19}`.**  A subgroup of order `5^b 19^d` has `b = 0` or `d = 0`. -/
theorem hall_5_19 (hX : Fintype.card X = 343)
    (h19 : ∀ g : G, orderOf g = 19 → (fixPts g : Finset X).card = 1)
    (h5 : ∀ g : G, orderOf g = 5 → (fixPts g : Finset X).card = 13)
    (H : Subgroup G) {b d : ℕ} (hH : Nat.card H = 5 ^ b * 19 ^ d) : b = 0 ∨ d = 0 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hb := exp_le (sylow5 hX h5) H hH
  have hd := exp_le (sylow19 hX h19) H (by rw [hH, mul_comm])
  by_contra hne
  have hb1 : b = 1 := by omega
  have hd1 : d = 1 := by omega
  subst hb1 hd1
  obtain ⟨-, -, -, -, -, -, hmod⟩ := hall_core (H := H) (q := 19) (r := 5) (c := 1) (by norm_num)
    (by rw [hH]; norm_num) (by rw [hH]; norm_num)
    (fun x hx => no_order_95 h19 h5 (x : G) (by rw [Subgroup.orderOf_coe, hx]))
  simp [Nat.ModEq] at hmod

/-- **Lemma `lem:hall`, `{5,7}`.**  A subgroup of order `5^b 7^c` has `b = 0` or `c = 0`. -/
theorem hall_5_7 (hX : Fintype.card X = 343)
    (h5 : ∀ g : G, orderOf g = 5 → (fixPts g : Finset X).card = 13)
    (h7 : ∀ g : G, orderOf g = 7 → ∀ x : X, g • x ≠ x)
    (H : Subgroup G) {b c : ℕ} (hH : Nat.card H = 5 ^ b * 7 ^ c) : b = 0 ∨ c = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hb := exp_le (sylow5 hX h5) H hH
  have hc := exp_le (sylow7 hX h7) H (by rw [hH, mul_comm])
  by_contra hne
  have hb1 : b = 1 := by omega
  subst hb1
  obtain ⟨-, -, -, -, -, -, hmod⟩ := hall_core (H := H) (q := 5) (r := 7) (c := c) (by norm_num)
    (by rw [hH, pow_one]) (by
      rw [hH]; exact Nat.coprime_mul_iff_left.mpr ⟨by norm_num, Nat.Coprime.pow_left _ (by norm_num)⟩)
    (fun x hx => no_order_35 h5 h7 (x : G) (by rw [Subgroup.orderOf_coe, hx]))
  interval_cases c <;> simp_all [Nat.ModEq]

/-- **Gordon's theorem** (quoted fact `R:Gordon`): no abelian group acts regularly on the points. -/
def GordonProperty (G X : Type*) [Group G] [MulAction G X] [Fintype X] : Prop :=
  ∀ N : Subgroup G, Nat.card N = Fintype.card X → (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) →
    (∀ n ∈ N, n ≠ 1 → ∀ x : X, n • x ≠ x) → False

/-- **Lemma `lem:hall`, `{7,19}`.**  A subgroup of order `7^c 19^d` has `c = 0` or `d = 0`. -/
theorem hall_7_19 (hX : Fintype.card X = 343)
    (h19 : ∀ g : G, orderOf g = 19 → (fixPts g : Finset X).card = 1)
    (h7 : ∀ g : G, orderOf g = 7 → ∀ x : X, g • x ≠ x) (hGordon : GordonProperty G X)
    (H : Subgroup G) {c d : ℕ} (hH : Nat.card H = 7 ^ c * 19 ^ d) : c = 0 ∨ d = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hc := exp_le (sylow7 hX h7) H hH
  have hd := exp_le (sylow19 hX h19) H (by rw [hH, mul_comm])
  by_contra hne
  have hd1 : d = 1 := by omega
  subst hd1
  obtain ⟨K, σ, hKn, hKc, hσo, hfix, hmod⟩ := hall_core (H := H) (q := 19) (r := 7) (c := c)
    (by norm_num) (by rw [hH, pow_one, mul_comm]) (by
      rw [hH]; exact Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_left _ (by norm_num), by norm_num⟩)
    (fun x hx => no_order_133 h19 h7 (x : G) (by rw [Subgroup.orderOf_coe, hx]))
  have hc3 : c = 3 := by
    interval_cases c <;> simp_all [Nat.ModEq]
  subst hc3
  have hab := abelian_of_fpf_343 K hKn hKc σ (by rw [← hσo]; exact pow_orderOf_eq_one σ) hfix
  -- `N = K` as a subgroup of `G`
  let N : Subgroup G := (K.map H.subtype)
  have hNc : Nat.card N = 7 ^ 3 := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, hKc]
  refine hGordon N (by rw [hNc, hX]; norm_num) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hab a ha b hb)
  · have hfree := free_of_prime (G := N) 7 hNc (univ : Finset X) (fun s hs y _ => by
      rw [Subgroup.smul_def]
      exact h7 s (by rw [Subgroup.orderOf_coe]; exact hs) y)
    intro n hn hn1 x
    have := hfree ⟨n, hn⟩ (fun h => hn1 (congrArg Subtype.val h)) x (mem_univ x)
    rwa [Subgroup.smul_def] at this

/-- **Theorem `thm:order`.**  Let `G` act on the `343` points with the fixed-point counts of
Proposition `prop:fixed`, let the prime divisors of `|G|` lie in `{3, 5, 7, 19}`
(Proposition `prop:fixed`(a)), let Hall `{p, q}`-subgroups exist (Feit–Thompson and Hall's
theorem), and assume Gordon's theorem.  Then `|G| = 3^a m` with `m ∈ {1, 5, 7, 19, 49, 343}`. -/
theorem thm_order (hX : Fintype.card X = 343)
    (h19 : ∀ g : G, orderOf g = 19 → (fixPts g : Finset X).card = 1)
    (h5 : ∀ g : G, orderOf g = 5 → (fixPts g : Finset X).card = 13)
    (h7 : ∀ g : G, orderOf g = 7 → ∀ x : X, g • x ≠ x) (hGordon : GordonProperty G X)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19)
    (hHall : ∀ p q : ℕ, p.Prime → q.Prime → ∃ H : Subgroup G,
      Nat.card H = p ^ (Nat.card G).factorization p * q ^ (Nat.card G).factorization q) :
    ∃ a m : ℕ, Nat.card G = 3 ^ a * m ∧ m ∈ ({1, 5, 7, 19, 49, 343} : Finset ℕ) := by
  have hG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  set v := (Nat.card G).factorization with hv
  have hprod : Nat.card G = 3 ^ v 3 * (5 ^ v 5 * 7 ^ v 7 * 19 ^ v 19) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hG]
    rw [Finsupp.prod_of_support_subset _ (s := {3, 5, 7, 19}) _ _ (by simp)]
    · simp [Finset.prod_insert, mul_assoc, hv]
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      rcases hprimes p hp.1 hp.2.1 with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hd, hb, hc⟩ := lem_sylow hX h19 h5 h7
  obtain ⟨H57, hH57⟩ := hHall 5 7 (by norm_num) (by norm_num)
  obtain ⟨H519, hH519⟩ := hHall 5 19 (by norm_num) (by norm_num)
  obtain ⟨H719, hH719⟩ := hHall 7 19 (by norm_num) (by norm_num)
  have e57 := hall_5_7 hX h5 h7 H57 hH57
  have e519 := hall_5_19 hX h19 h5 H519 hH519
  have e719 := hall_7_19 hX h19 h7 hGordon H719 hH719
  have key : ∀ b c d : ℕ, b ≤ 1 → c ≤ 3 → d ≤ 1 → (b = 0 ∨ c = 0) → (b = 0 ∨ d = 0) →
      (c = 0 ∨ d = 0) → 5 ^ b * 7 ^ c * 19 ^ d ∈ ({1, 5, 7, 19, 49, 343} : Finset ℕ) := by
    intro b c d hb hc hd h1 h2 h3
    interval_cases b <;> interval_cases c <;> interval_cases d <;> first | omega | decide
  exact ⟨v 3, _, hprod, key _ _ _ hb hc hd e57 e519 e719⟩

end Action

end Groups

end Plane18
