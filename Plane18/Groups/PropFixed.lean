import Plane18.Order3.Fixed
import Plane18.Groups.M7

/-!
# Proposition `prop:fixed` for `p ≥ 19`, and the bridge to the group files

Proposition `prop:fixed` of `plane18-collineation-groups`, the cases that need no subplane
argument (no Bruck):

* `pencil_modEq`: the fixed lines through a fixed point number `≡ n + 1 (mod p)` (dual of
  `Collineation.card_fixed_on_line_modEq`, via `Order3.dualColl`);
* `eq_one_of_pencil_fixed`: if `p ≥ 19` and every line through a fixed point is fixed, then
  `σ = 1` (each of these lines carries `≡ 19 (mod p)`, hence `19`, fixed points);
* `no_fixed_point_of_ge_20`: for `p ≥ 20`, `σ ≠ 1` fixes no point (so `p ∣ 343`; with
  `no_prime_ge_20`: no collineation of prime order `p ≥ 20`, part of (a));
* `fixed19`: (b) a collineation of order `19` fixes exactly one point `P` and one line `ℓ`,
  with `P ∉ ℓ`;
* `fixPts_card_19`: the same for a group action, i.e. the hypothesis `h19` of `Sylow.lean` and
  `Hall.lean`, for a faithful action;
* `card_fixPts_le_20`: the hypothesis `h3` of `M7.lean` from `Order3.classification`
  (Bruck's theorem and Hughes' parity as hypotheses, as there).

Not formalised here: (a) for `p = 11, 13`, (c) `p = 7` and (d) `p = 5` (they use a fixed
quadrangle spanning a subplane and Bruck's theorem); (e) `p = 3` is `Order3.classification`.
-/

open Finset MulAction
open scoped Classical

set_option linter.unusedSectionVars false

namespace Plane18

namespace Groups

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

/-- The fixed lines through a fixed point number `≡ n + 1 (mod p)`. -/
theorem pencil_modEq (hn : 1 ≤ n) (σ : Collineation pl) (p : ℕ) [Fact p.Prime]
    (hσ : σ.toP ^ p = 1) (x : P) (hx : σ.toP x = x) :
    n + 1 ≡ (σ.fixedLines.filter fun m => pl.inc x m).card [MOD p] :=
  (Order3.dualColl σ).card_fixed_on_line_modEq p (Order3.toL_pow_eq_one hn σ hσ) x hx

/-- If `p ≥ 19` and all lines through a fixed point `x` are fixed, then `σ = 1`. -/
theorem eq_one_of_pencil_fixed (pl : ProjectivePlane P L 18) (σ : Collineation pl) (p : ℕ)
    [Fact p.Prime] (hp : 19 ≤ p) (hσ : σ.toP ^ p = 1) (x : P) (hx : σ.toP x = x)
    (hall : ∀ m, pl.inc x m → σ.toL m = m) : σ.toP = 1 := by
  ext y
  simp only [Equiv.Perm.one_apply]
  by_cases hxy : x = y
  · rw [← hxy, hx]
  obtain ⟨m, ⟨hxm, hym⟩, -⟩ := pl.line_through x y hxy
  have hmod := σ.card_fixed_on_line_modEq p hσ m (hall m hxm)
  have hle : (σ.fixedPts.filter fun z => pl.inc z m).card ≤ 19 := Order3.cnt_le σ m
  have hpos : 1 ≤ (σ.fixedPts.filter fun z => pl.inc z m).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Order3.mem_fixedPts.mpr hx, hxm⟩⟩
  have h19 : (σ.fixedPts.filter fun z => pl.inc z m).card = 19 := by
    unfold Nat.ModEq at hmod
    rcases Nat.lt_or_ge (σ.fixedPts.filter fun z => pl.inc z m).card 19 with h | h
    · exfalso
      have e1 : (18 + 1) % p = 19 % p := rfl
      rcases Nat.eq_or_lt_of_le hp with rfl | hp'
      · rw [Nat.mod_eq_of_lt h] at hmod; norm_num at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega : 19 < p), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · omega
  have hsub : (σ.fixedPts.filter fun z => pl.inc z m) = univ.filter fun z => pl.inc z m := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_filter, mem_univ, true_and] at hz ⊢; exact hz.2
    · rw [pl.card_on_line, h19]
  have : y ∈ σ.fixedPts.filter fun z => pl.inc z m := by
    rw [hsub]; simpa using hym
  exact Order3.mem_fixedPts.mp (Finset.mem_filter.mp this).1

/-- For `p ≥ 19` the fixed lines through a fixed point of `σ ≠ 1` number `19 - p k < 19`; for
`p ≥ 20` there are none, and for `p = 19` none either. -/
theorem pencil_empty (pl : ProjectivePlane P L 18) (σ : Collineation pl) (p : ℕ)
    [Fact p.Prime] (hp : 19 ≤ p) (hσ : σ.toP ^ p = 1) (hne : σ.toP ≠ 1) (x : P)
    (hx : σ.toP x = x) : (σ.fixedLines.filter fun m => pl.inc x m).card = 0 := by
  have hmod := pencil_modEq (by norm_num) σ p hσ x hx
  have hle : (σ.fixedLines.filter fun m => pl.inc x m).card ≤ 19 := by
    have h1 := pl.card_through x
    have h2 : (σ.fixedLines.filter fun m => pl.inc x m).card ≤
        (univ.filter fun m => pl.inc x m).card := Finset.card_le_card (fun m hm => by
      simp only [Finset.mem_filter, mem_univ, true_and] at hm ⊢; exact hm.2)
    omega
  have hne19 : (σ.fixedLines.filter fun m => pl.inc x m).card ≠ 19 := by
    intro h19
    apply hne
    refine eq_one_of_pencil_fixed pl σ p hp hσ x hx (fun m hm => ?_)
    have hsub : (σ.fixedLines.filter fun m => pl.inc x m) = univ.filter fun m => pl.inc x m := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_filter, mem_univ, true_and] at hz ⊢; exact hz.2
      · rw [pl.card_through, h19]
    have : m ∈ σ.fixedLines.filter fun m => pl.inc x m := by rw [hsub]; simpa using hm
    exact Order3.mem_fixedLines.mp (Finset.mem_filter.mp this).1
  unfold Nat.ModEq at hmod
  rcases Nat.eq_or_lt_of_le hp with rfl | hp'
  · have : (σ.fixedLines.filter fun m => pl.inc x m).card < 19 := by omega
    rw [Nat.mod_eq_of_lt this] at hmod; norm_num at hmod; omega
  · rw [Nat.mod_eq_of_lt (by omega : 18 + 1 < p), Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- **Proposition `prop:fixed`(a), `p ≥ 20`.**  A collineation `σ ≠ 1` with `σ^p = 1`, `p ≥ 20`
prime, fixes no point. -/
theorem no_fixed_point_of_ge_20 (pl : ProjectivePlane P L 18) (σ : Collineation pl) (p : ℕ)
    [Fact p.Prime] (hp : 20 ≤ p) (hσ : σ.toP ^ p = 1) (hne : σ.toP ≠ 1) (x : P) :
    σ.toP x ≠ x := by
  intro hx
  have h0 := pencil_empty pl σ p (by omega) hσ hne x hx
  have hmod := pencil_modEq (by norm_num) σ p hσ x hx
  rw [h0] at hmod
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt (by omega : 18 + 1 < p)] at hmod
  simp at hmod

/-- **Proposition `prop:fixed`(a), `p ≥ 20`.**  There is no collineation of prime order `p ≥ 20`:
it would fix no point, so `p ∣ 343`. -/
theorem no_prime_ge_20 (pl : ProjectivePlane P L 18) (σ : Collineation pl) (p : ℕ)
    [hp : Fact p.Prime] (hp20 : 20 ≤ p) (hσ : σ.toP ^ p = 1) : σ.toP = 1 := by
  by_contra hne
  have hmod := σ.card_fixedPts_modEq p hσ
  have h0 : σ.fixedPts.card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      (fun x _ => no_fixed_point_of_ge_20 pl σ p hp20 hσ hne x))
  rw [h0, pl.card_points] at hmod
  have hd : p ∣ 343 := (Nat.modEq_zero_iff_dvd).mp hmod
  have : p ∣ 7 ^ 3 := by norm_num; exact hd
  have h7 := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow this)
  omega

/-- **Proposition `prop:fixed`(b).**  A collineation `σ ≠ 1` with `σ^19 = 1` fixes exactly one
point `x` and exactly one line `ℓ`, and `x ∉ ℓ`. -/
theorem fixed19 (pl : ProjectivePlane P L 18) (σ : Collineation pl) (hσ : σ.toP ^ 19 = 1)
    (hne : σ.toP ≠ 1) :
    ∃ (x : P) (ℓ : L), ¬ pl.inc x ℓ ∧ σ.fixedPts = {x} ∧ σ.fixedLines = {ℓ} := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hmod := σ.card_fixedPts_modEq 19 hσ
  rw [pl.card_points] at hmod
  obtain ⟨x, hx⟩ : σ.fixedPts.Nonempty := by
    rw [← Finset.card_pos]
    unfold Nat.ModEq at hmod
    by_contra h
    push Not at h
    rw [Nat.le_zero.mp h] at hmod
    norm_num at hmod
  have hxf := Order3.mem_fixedPts.mp hx
  have h0 := pencil_empty pl σ 19 le_rfl hσ hne x hxf
  have hpts : σ.fixedPts = {x} := by
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro hy
      by_contra hxy
      obtain ⟨m, ⟨hxm, hym⟩, -⟩ := pl.line_through x y (Ne.symm hxy)
      have hm := σ.fixed_line_of_fixed_points hxf (Order3.mem_fixedPts.mp hy) (Ne.symm hxy) hxm hym
      have : m ∈ σ.fixedLines.filter fun m => pl.inc x m :=
        Finset.mem_filter.mpr ⟨Order3.mem_fixedLines.mpr hm, hxm⟩
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    · rintro rfl; exact hx
  have hcard := σ.card_fixedPts_eq_card_fixedLines (by norm_num)
  rw [hpts, Finset.card_singleton] at hcard
  obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp hcard.symm
  refine ⟨x, ℓ, fun hxℓ => ?_, hpts, hℓ⟩
  have : ℓ ∈ σ.fixedLines.filter fun m => pl.inc x m :=
    Finset.mem_filter.mpr ⟨by rw [hℓ]; exact Finset.mem_singleton_self ℓ, hxℓ⟩
  rw [Finset.card_eq_zero.mp h0] at this
  simp at this

variable {G : Type*} [Group G] [MulAction G P] [MulAction G L]

lemma toColl_pow (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (g : G) (k : ℕ) : (toColl hinc g).toP ^ k = MulAction.toPerm (g ^ k) := by
  change (MulAction.toPerm g : Equiv.Perm P) ^ k = _
  exact (map_pow (MulAction.toPermHom G P) g k).symm

lemma toColl_ne_one [FaithfulSMul G P]
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    {g : G} (hg : g ≠ 1) : (toColl hinc g).toP ≠ 1 := by
  intro h
  apply hg
  apply eq_of_smul_eq_smul (α := P)
  intro x
  have := congrArg (fun f : Equiv.Perm P => f x) h
  simpa [toColl] using this

/-- **Hypothesis `h19` of `Sylow.lean`/`Hall.lean`** from Proposition `prop:fixed`(b): for a
faithful action, an element of order `19` fixes exactly one point. -/
theorem fixPts_card_19 [FaithfulSMul G P] (pl : ProjectivePlane P L 18)
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (g : G) (hg : orderOf g = 19) : (fixPts g : Finset P).card = 1 := by
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  have hσ : (toColl hinc g).toP ^ 19 = 1 := by
    rw [toColl_pow, ← hg, pow_orderOf_eq_one]; ext; simp
  obtain ⟨x, ℓ, -, hpts, -⟩ := fixed19 pl (toColl hinc g) hσ (toColl_ne_one hinc hg1)
  rw [← toColl_fixedPts hinc, hpts, Finset.card_singleton]

/-- **Hypothesis `h3` of `M7.lean`** from Lemma `coll`, `p = 3` (`Order3.classification`, with
Bruck's theorem and Hughes' parity `hodd` as hypotheses there): for a faithful action, an element of
order `3` fixes at most `19 ≤ 20` points. -/
theorem card_fixPts_le_20 [FaithfulSMul G P] (pl : ProjectivePlane P L 18)
    (hBruck : pl.BruckProperty)
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (hodd : ∀ g : G, orderOf g = 3 → Odd (fixPts g : Finset P).card)
    (g : G) (hg : orderOf g = 3) : (fixPts g : Finset P).card ≤ 20 := by
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  have hσ : (toColl hinc g).toP ^ 3 = 1 := by
    rw [toColl_pow, ← hg, pow_orderOf_eq_one]; ext; simp
  have hodd' : Odd (toColl hinc g).fixedPts.card := by rw [toColl_fixedPts]; exact hodd g hg
  rcases Order3.classification pl hBruck (toColl hinc g) hσ (toColl_ne_one hinc hg1) hodd' with
    hS | ⟨-, -, -, -, -, -, -, hk⟩
  · rw [← toColl_fixedPts hinc, hS.card]; norm_num
  · rw [← toColl_fixedPts hinc]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega

end Groups

end Plane18
