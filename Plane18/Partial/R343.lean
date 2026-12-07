import Mathlib

/-!
# Lemma `R343` of the paper

`paper/main.tex`, Section 10: for no group `H` of order `343` is there `D ∈ ℤ[H]` (negative
coefficients allowed) with `D D^(-1) = 18 + Ĥ` (`no_group_ring_solution`).

The proof here differs from the paper's (which uses `H/H'`, characters and the inertness of `3`
in `ℚ(ζ_{7^k})`) and avoids cyclotomic fields:

* Abelian quotient: `Q = H` if `H` is abelian, otherwise `Q = H / Z(H)` of order `49`
  (`|Z(H)| = 49` or `343` would make `H` abelian).  The image `D̄ ∈ ℤ[Q]` satisfies
  `D̄ D̄^(-1) = 18 + k Q̂` with `k = |ker| ∈ {1, 7}` (`push_conv`).
* Modulo `3` (`eq_smul_hat`): in `𝔽₃[Q]` the Frobenius gives `E^(3^m) = Σ e_g g^(3^m)`; as
  `3^147 ≡ -1` and `3^294 ≡ 1 (mod 343)`, `E^(-1) = E^(3^147)` and `x^(3^294) = x` (so `𝔽₃[Q]`
  is reduced).  From `E E^(-1) = Q̂` (`Q̂` idempotent, `|Q| ≡ 1 (mod 3)`) the part
  `E (1 - Q̂)` is nilpotent, hence `0`: all coefficients of `D̄` are congruent mod `3`.
* Size (`no_solution_of_quotient`): `Σ D̄(y)² = 18 + k ∈ {19, 25}`; if all coefficients are
  `≡ 0` then `9 ∣ 18 + k`, otherwise all are non-zero and `18 + k ≥ |Q| ≥ 49`.
-/

open Finset MonoidAlgebra
open scoped Classical

set_option linter.unusedSectionVars false

namespace Plane18.R343

section core

variable {Q : Type*} [CommGroup Q] [Fintype Q]

instance charP3 : CharP (MonoidAlgebra (ZMod 3) Q) 3 :=
  charP_of_injective_ringHom (f := singleOneRingHom (R := ZMod 3) (M := Q))
    (fun _ _ h => single_right_injective h) 3

lemma pow_three_pow (k : ℕ) (x : MonoidAlgebra (ZMod 3) Q) :
    x ^ (3 ^ k) = mapDomainRingHom (ZMod 3) (powMonoidHom (3 ^ k) : Q →* Q) x := by
  have h : iterateFrobenius (MonoidAlgebra (ZMod 3) Q) 3 k
      = mapDomainRingHom (ZMod 3) (powMonoidHom (3 ^ k) : Q →* Q) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r; simp [iterateFrobenius_def, single_pow, ZMod.pow_card_pow]
    · intro m; simp [iterateFrobenius_def, single_pow]
  rw [← iterateFrobenius_def, h]

/-- `x ↦ x^(-1)` on coefficients. -/
noncomputable def star (x : MonoidAlgebra (ZMod 3) Q) : MonoidAlgebra (ZMod 3) Q :=
  mapDomainRingHom (ZMod 3) (invMonoidHom : Q →* Q) x

/-- `Q̂ = ∑ g`. -/
noncomputable def hat : MonoidAlgebra (ZMod 3) Q := ∑ g : Q, single g 1

/-- The augmentation. -/
noncomputable def aug (x : MonoidAlgebra (ZMod 3) Q) : ZMod 3 := ∑ g : Q, x.coeff g

lemma aug_add (x y : MonoidAlgebra (ZMod 3) Q) : aug (x + y) = aug x + aug y := by
  simp [aug, coeff_add, Finset.sum_add_distrib]

lemma aug_single (m : Q) (r : ZMod 3) : aug (single m r) = r := by
  simp [aug, coeff_single, Finsupp.single_apply]

lemma coeff_hat (g : Q) : (hat : MonoidAlgebra (ZMod 3) Q).coeff g = 1 := by
  simp [hat, coeff_sum, coeff_single, Finsupp.single_apply]

lemma mul_hat (x : MonoidAlgebra (ZMod 3) Q) : x * hat = aug x • hat := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [aug]
  | add x y hx hy => rw [add_mul, hx, hy, aug_add, add_smul]
  | single m r =>
    rw [aug_single, hat, Finset.mul_sum, Finset.smul_sum]
    simp only [single_mul_single, mul_one, smul_single', mul_one]
    exact Fintype.sum_equiv (Equiv.mulLeft m) _ _ (fun _ => rfl)

lemma hat_mul_hat (hQ : (Fintype.card Q : ZMod 3) = 1) :
    (hat : MonoidAlgebra (ZMod 3) Q) * hat = hat := by
  rw [mul_hat]
  have : aug (hat : MonoidAlgebra (ZMod 3) Q) = 1 := by
    simp [aug, coeff_hat, hQ]
  rw [this, one_smul]

/-- **Core of Lemma `R343`, modulo 3.** Let `Q` be a finite abelian group with `|Q| ≡ 1 (mod 3)`
in which `g^(3^147) = g⁻¹` and `g^(3^294) = g` (e.g. any group of exponent dividing `343`, as
`3^147 ≡ -1 (mod 343)`).  If `E ∈ 𝔽₃[Q]` satisfies `E E^(-1) = Q̂`, then `E` is a multiple of
`Q̂`: all its coefficients are equal.  (Frobenius: `E^(-1) = E^(3^147)`, and `𝔽₃[Q]` is reduced
since `x^(3^294) = x`.) -/
theorem eq_smul_hat (hQ : (Fintype.card Q : ZMod 3) = 1)
    (h1 : ∀ g : Q, g ^ (3 ^ 147) = g⁻¹) (h2 : ∀ g : Q, g ^ (3 ^ 294) = g)
    (E : MonoidAlgebra (ZMod 3) Q) (hE : E * star E = hat) : E = aug E • hat := by
  have hstar : star E = E ^ (3 ^ 147) := by
    rw [pow_three_pow, star]
    congr 2
    ext g; simp only [powMonoidHom_apply, invMonoidHom_apply, h1 g]
  have hid : ∀ x : MonoidAlgebra (ZMod 3) Q, x ^ (3 ^ 294) = x := by
    intro x
    rw [pow_three_pow]
    have : (powMonoidHom (3 ^ 294) : Q →* Q) = MonoidHom.id Q := by
      ext g; simp only [powMonoidHom_apply, MonoidHom.id_apply, h2 g]
    rw [this, mapDomainRingHom_id]; rfl
  have hN : E ^ (3 ^ 147 + 1) = hat := by
    rw [pow_succ, ← hstar, mul_comm, hE]
  have he := hat_mul_hat hQ
  set F := E * (1 - hat) with hFdef
  have hF : F ^ (3 ^ 147 + 1) = 0 := by
    rw [hFdef, mul_pow, hN, pow_succ, mul_left_comm, mul_sub, mul_one, he, sub_self, mul_zero]
  have hle : 3 ^ 147 + 1 ≤ 3 ^ 294 := by
    have h3 : 2 ≤ 3 ^ 147 := le_trans (by norm_num) (Nat.le_self_pow (by norm_num) 3)
    rw [show 294 = 147 + 147 from rfl, pow_add]
    nlinarith
  have hF0 : F = 0 := by
    rw [← hid F, ← Nat.add_sub_cancel' hle, pow_add, hF, zero_mul]
  have : E = E * hat := by
    have : E * (1 - hat) = 0 := hF0
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this
  calc E = E * hat := this
    _ = aug E • hat := mul_hat E

/-- The element `∑ a(g) g` of `𝔽₃[Q]`. -/
noncomputable def ofFun (a : Q → ZMod 3) : MonoidAlgebra (ZMod 3) Q := ∑ g : Q, single g (a g)

lemma coeff_ofFun (a : Q → ZMod 3) (x : Q) : (ofFun a).coeff x = a x := by
  simp [ofFun, coeff_sum, coeff_single, Finsupp.single_apply]

lemma ofFun_mul_star (a : Q → ZMod 3) :
    ofFun a * star (ofFun a) = ∑ g : Q, ∑ h : Q, single (g * h⁻¹) (a g * a h) := by
  simp only [ofFun, star, map_sum, mapDomainRingHom_apply, mapDomain_single, invMonoidHom_apply,
    Finset.sum_mul_sum, single_mul_single]

/-- **Lemma `R343`, modulo 3, in coefficient form.** If `a : Q → 𝔽₃` satisfies
`∑_h a(xh) a(h) = 1` for every `x` (i.e. `A A^(-1) = Q̂`), then `a` is constant. -/
theorem const_of_conv (hQ : (Fintype.card Q : ZMod 3) = 1)
    (h1 : ∀ g : Q, g ^ (3 ^ 147) = g⁻¹) (h2 : ∀ g : Q, g ^ (3 ^ 294) = g)
    (a : Q → ZMod 3) (ha : ∀ x : Q, ∑ h : Q, a (x * h) * a h = 1) (g : Q) :
    a g = ∑ y : Q, a y := by
  have hE : ofFun a * star (ofFun a) = hat := by
    rw [ofFun_mul_star]
    ext x
    simp only [coeff_sum, coeff_single, coeff_hat]
    simp only [Finsupp.finsetSum_apply]
    rw [← ha x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (x * h)]
    · rw [Finsupp.single_apply, ite_eq_left (mul_inv_cancel_right x h)]
    · intro b _ hb
      rw [Finsupp.single_apply, ite_eq_right]
      intro e; apply hb; rw [← e, inv_mul_cancel_right]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have := congrArg (fun y => y.coeff g) (eq_smul_hat hQ h1 h2 _ hE)
  simp only [coeff_ofFun, coeff_smul] at this
  rw [this, Finsupp.smul_apply, coeff_hat, smul_eq_mul, mul_one, aug]
  simp [coeff_ofFun]

end core

section integer

variable {H Q : Type*} [Group H] [Fintype H] [CommGroup Q] [Fintype Q]

lemma fiber_card (π : H →* Q) (hπ : Function.Surjective π) (x : Q) :
    (univ.filter fun g => π g = x).card = (univ.filter fun g => π g = 1).card := by
  obtain ⟨g0, rfl⟩ := hπ x
  refine Finset.card_bij (fun g _ => g0⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [map_mul, hg, map_inv, inv_mul_cancel]
  · intro a _ b _ h; exact mul_left_cancel h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨g0 * b, by simp [hb], by group⟩

/-- The image `D̄(q) = ∑_{π h = q} D(h)` of `D ∈ ℤ[H]` in `ℤ[Q]`. -/
noncomputable def push (π : H →* Q) (D : H → ℤ) (q : Q) : ℤ :=
  ∑ h ∈ univ.filter (fun h => π h = q), D h

/-- `D D^(-1) = 18 + Ĥ` maps to `D̄ D̄^(-1) = 18 + (fibre size) Q̂`. -/
lemma push_conv (π : H →* Q) (D : H → ℤ)
    (hD : ∀ g : H, ∑ y : H, D (g * y) * D y = (if g = 1 then 18 else 0) + 1) (x : Q) :
    ∑ y : Q, push π D (x * y) * push π D y
      = (if x = 1 then 18 else 0) + ((univ.filter fun g => π g = x).card : ℤ) := by
  set F := univ.filter fun g : H => π g = x
  have step1 : ∀ b : H, push π D (x * π b) = ∑ g ∈ F, D (g * b) := by
    intro b
    unfold push
    refine (Finset.sum_bij (fun g _ => g * b) ?_ ?_ ?_ ?_).symm
    · intro g hg
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_mul, hg]
    · intro a _ c _ h; exact mul_right_cancel h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨a * b⁻¹, ?_, by group⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, ha, map_inv, mul_inv_cancel_right]
    · intro _ _; rfl
  calc ∑ y : Q, push π D (x * y) * push π D y
      = ∑ y : Q, ∑ b ∈ univ.filter (fun b => π b = y), push π D (x * π b) * D b := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hy : push π D y = ∑ b ∈ univ.filter (fun b => π b = y), D b := rfl
        rw [hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [(Finset.mem_filter.mp hb).2]
    _ = ∑ b : H, push π D (x * π b) * D b := Finset.sum_fiberwise _ _ _
    _ = ∑ b : H, ∑ g ∈ F, D (g * b) * D b := by simp_rw [step1, Finset.sum_mul]
    _ = ∑ g ∈ F, ∑ b : H, D (g * b) * D b := Finset.sum_comm
    _ = ∑ g ∈ F, ((if g = 1 then 18 else 0) + 1) := Finset.sum_congr rfl fun g _ => hD g
    _ = (if x = 1 then 18 else 0) + (F.card : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, map_one, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        by_cases hx : x = 1
        · subst hx; simp
        · simp [hx, Ne.symm hx]

lemma pow_eq_pow_mod_343 (hexp : ∀ g : Q, g ^ 343 = 1) (g : Q) (n : ℕ) :
    g ^ n = g ^ (n % 343) := by
  conv_lhs => rw [← Nat.mod_add_div n 343, pow_add, pow_mul, hexp, one_pow, mul_one]

set_option exponentiation.threshold 300 in
/-- The arithmetic heart of Lemma `R343`: an abelian quotient `Q` of `H` (fibres of size `k`)
with `|Q| ≡ k ≡ 1 (mod 3)`, `18 + k < |Q|` and exponent dividing `343` leaves no
`D` with `D D^(-1) = 18 + Ĥ`. -/
theorem no_solution_of_quotient (π : H →* Q) (hπ : Function.Surjective π) (k : ℕ)
    (hk : (univ.filter fun g => π g = 1).card = k) (hk3 : k % 3 = 1)
    (hQbig : 18 + k < Fintype.card Q) (hQ3 : Fintype.card Q % 3 = 1)
    (hexp : ∀ g : Q, g ^ 343 = 1) (D : H → ℤ)
    (hD : ∀ g : H, ∑ y : H, D (g * y) * D y = (if g = 1 then 18 else 0) + 1) : False := by
  set Db := push π D with hDb
  have hconv : ∀ x, ∑ y, Db (x * y) * Db y = (if x = 1 then 18 else 0) + (k : ℤ) := by
    intro x; rw [hDb, push_conv π D hD x, fiber_card π hπ x, hk]
  have h1 : ∀ g : Q, g ^ (3 ^ 147) = g⁻¹ := by
    intro g
    rw [pow_eq_pow_mod_343 hexp, show 3 ^ 147 % 343 = 342 by decide, eq_inv_iff_mul_eq_one,
      ← pow_succ, hexp]
  have h2 : ∀ g : Q, g ^ (3 ^ 294) = g := by
    intro g
    rw [pow_eq_pow_mod_343 hexp, show 3 ^ 294 % 343 = 1 by decide, pow_one]
  have ha : ∀ x : Q, ∑ h, (Db (x * h) : ZMod 3) * (Db h : ZMod 3) = 1 := by
    intro x
    have := congrArg (Int.cast : ℤ → ZMod 3) (hconv x)
    push_cast at this
    rw [this]
    have hk' : (k : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod, hk3]; simp
    have h18 : (18 : ZMod 3) = 0 := by decide
    split_ifs <;> simp [hk', h18]
  have hQ : (Fintype.card Q : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod, hQ3]; simp
  have hc := const_of_conv hQ h1 h2 (fun q => (Db q : ZMod 3)) ha
  have hS : ∑ y, Db y * Db y = 18 + (k : ℤ) := by simpa using hconv 1
  by_cases c0 : (∑ y, (Db y : ZMod 3)) = 0
  · have h3 : ∀ y, (3 : ℤ) ∣ Db y := fun y =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by rw [hc y]; exact c0)
    have h9 : (9 : ℤ) ∣ ∑ y, Db y * Db y := Finset.dvd_sum fun y _ => by
      obtain ⟨t, ht⟩ := h3 y; exact ⟨t * t, by rw [ht]; ring⟩
    rw [hS] at h9
    omega
  · have hne : ∀ y, Db y ≠ 0 := fun y h => c0 (by rw [← hc y, h]; simp)
    have hge : ∀ y ∈ (univ : Finset Q), (1 : ℤ) ≤ Db y * Db y := fun y _ => by
      rcases lt_or_gt_of_ne (hne y) with h | h <;> nlinarith
    have := Finset.card_nsmul_le_sum _ _ 1 hge
    rw [hS, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    omega

end integer

section group

/-- **Lemma `R343`.** For no group `H` of order `343` is there `D ∈ ℤ[H]` (negative coefficients
allowed) with `D D^(-1) = 18 + Ĥ`; in coefficients, `∑_y D(g y) D(y) = 18·[g = 1] + 1`.
Abelian quotient used: `H` itself if `H` is abelian, `H / Z(H)` (order `49`) otherwise. -/
theorem no_group_ring_solution {H : Type*} [Group H] [Fintype H] (hH : Fintype.card H = 343)
    (D : H → ℤ) (hD : ∀ g : H, ∑ y : H, D (g * y) * D y = (if g = 1 then 18 else 0) + 1) :
    False := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_cases hab : ∀ a b : H, a * b = b * a
  · let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hab }
    refine no_solution_of_quotient (H := H) (Q := H) (MonoidHom.id H) (fun x => ⟨x, rfl⟩) 1 ?_
      (by norm_num) (by rw [hH]; norm_num) (by rw [hH]) (fun g => by
        rw [← hH]; exact pow_card_eq_one) D hD
    rw [Finset.card_eq_one]; exact ⟨1, by ext; simp⟩
  · have hH' : Nat.card H = 7 ^ 3 := by rw [Nat.card_eq_fintype_card, hH]; norm_num
    obtain ⟨j, hj0, hj⟩ := IsPGroup.card_center_eq_prime_pow hH' (by norm_num)
    have hjle : j ≤ 3 := by
      have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.center H)
      rw [hj, hH'] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hdvd
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
    rw [hH', hj] at hq
    interval_cases j
    · -- `|Z(H)| = 7`: `Q = H / Z(H)` has order `49`
      have hQ : Nat.card (H ⧸ Subgroup.center H) = 7 ^ 2 := by
        have : Nat.card (H ⧸ Subgroup.center H) * 7 = 49 * 7 := by rw [← pow_one 7, ← hq]; norm_num
        rw [Nat.mul_right_cancel (by norm_num) this]; norm_num
      let _ : CommGroup (H ⧸ Subgroup.center H) := IsPGroup.commGroupOfCardEqPrimeSq hQ
      let _ : Fintype (H ⧸ Subgroup.center H) := Fintype.ofFinite _
      have hQf : Fintype.card (H ⧸ Subgroup.center H) = 49 := by
        rw [← Nat.card_eq_fintype_card, hQ]; norm_num
      refine no_solution_of_quotient (QuotientGroup.mk' (Subgroup.center H))
        (QuotientGroup.mk'_surjective _) 7 ?_ (by norm_num) (by rw [hQf]; norm_num)
        (by rw [hQf]) (fun g => ?_) D hD
      · rw [show (7 : ℕ) = Fintype.card (Subgroup.center H) by
          rw [← Nat.card_eq_fintype_card, hj, pow_one], Fintype.card_subtype]
        congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact QuotientGroup.eq_one_iff g
      · have : g ^ 49 = 1 := by rw [← hQf]; exact pow_card_eq_one
        rw [show 343 = 49 * 7 by norm_num, pow_mul, this, one_pow]
    · -- `|Z(H)| = 49`: `H / Z(H)` is cyclic, so `H` is abelian
      have hQ : Nat.card (H ⧸ Subgroup.center H) = 7 := by
        have : Nat.card (H ⧸ Subgroup.center H) * 7 ^ 2 = 7 * 7 ^ 2 := by rw [← hq]; norm_num
        exact Nat.mul_right_cancel (by norm_num) this
      have : IsCyclic (H ⧸ Subgroup.center H) := isCyclic_of_prime_card hQ
      have hc := (QuotientGroup.mk' (Subgroup.center H)).isMulCommutative_of_isCyclic_of_ker_le_center
        (QuotientGroup.ker_mk' _).le
      exact hab fun a b => hc.is_comm.comm a b
    · -- `|Z(H)| = 343`: `H` is abelian
      have htop : Subgroup.center H = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [hj, hH']
      exact hab fun a b => by
        have ha : a ∈ Subgroup.center H := htop ▸ Subgroup.mem_top a
        exact (Subgroup.mem_center_iff.mp ha b).symm

end group

end Plane18.R343
