import Plane18.Order3.Fixed
import Plane18.Groups.M7

/-!
# Proposition `prop:fixed` of `plane18-collineation-groups` (general `p`)

For a collineation `σ ≠ 1` of prime order `p` of a plane of order `18`.  Quoted facts as
hypotheses: Bruck's theorem (`pl.BruckProperty`), Hughes (`p ≠ 2`), the computer result `R:17`
(`p ≠ 17`).

* `pencil_modEq`: the fixed lines through a fixed point number `≡ n + 1 (mod p)` (dual of
  `Collineation.card_fixed_on_line_modEq`, via `Order3.dualColl`);
* `eq_one_of_pencil_fixed`, `pencil_empty`: for `p ≥ 19`, a fixed point of `σ ≠ 1` lies on no fixed
  line (if all lines through it were fixed, each would carry `≡ 19`, hence `19`, fixed points);
  no "central collineation" fact is needed;
* `no_prime_ge_20`, `no_11_13`, `prime_order_mem`: (a) `p ∈ {3, 5, 7, 19}`;
* `fixed19`: (b) exactly one fixed point `P` and one fixed line `ℓ`, `P ∉ ℓ` (no Bruck);
* `fixed7`: (c) no fixed point; `fixed5`: (d) `Fix(σ)` is a subplane of order `3`;
* `subplane_of_quad`: a fixed quadrangle spans a subplane of order `c - 1`, `c ∈ {3, 4}`,
  `c ≡ 19 (mod p)` (the argument of `Order3.isSubplane_of_quad`, for any `p`);
  `subplane_of_fixed_point`: if `19 mod p ≥ 4`, a fixed point already gives a fixed quadrangle
  (two fixed lines through it with `≥ 4` fixed points each); this replaces the case analysis
  on `r` and the central-collineation argument of the paper.
* (e) `p = 3` is `Order3.classification`.

Bridges to the group files (faithful action of `G` on the points): `fixPts_card_19`,
`fixPts_card_5`, `no_fix_7` (hypotheses `h19`, `h5`, `h7` of `Sylow.lean`, `Hall.lean`,
`M7.lean`), `card_fixPts_le_20` (hypothesis `h3` of `M7.lean`, from `Order3.classification`), and
`thm_order_plane`: Theorem `thm:order` with only Bruck, Hughes, `R:17`, Gordon and the existence of
Hall subgroups as hypotheses.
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

/-! ### A fixed quadrangle spans a subplane (any prime `p`) -/

/-- A fixed quadrangle of `σ ≠ 1` (`σ^p = 1`) in a plane of order `18` with Bruck's theorem: every
fixed line carries `c ∈ {3, 4}` fixed points with `c ≡ 19 (mod p)`, and `Fix(σ)` is a subplane of
order `c - 1`.  (The argument of `Order3.isSubplane_of_quad`, for any `p`.) -/
theorem subplane_of_quad (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (σ : Collineation pl) (p : ℕ) [Fact p.Prime] (hσ : σ.toP ^ p = 1) (hne : σ.toP ≠ 1)
    {A B C D : P} (hA : σ.toP A = A) (hB : σ.toP B = B) (hC : σ.toP C = C) (hD : σ.toP D = D)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (h1 : ¬ Collinear3 pl A B C) (h2 : ¬ Collinear3 pl A B D) (h3 : ¬ Collinear3 pl A C D)
    (h4 : ¬ Collinear3 pl B C D) :
    ∃ c : ℕ, (c = 3 ∨ c = 4) ∧ 19 ≡ c [MOD p] ∧ pl.IsSubplane σ.fixedPts (c - 1) := by
  obtain ⟨c, hc⟩ := Order3.cnt_const σ hA hB hC hD hAB hAC h1 h2 h3 h4
  obtain ⟨mBC, ⟨hBmBC, hCmBC⟩, _⟩ := pl.line_through B C hBC
  have fBC := σ.fixed_line_of_fixed_points hB hC hBC hBmBC hCmBC
  have hAmBC : ¬ pl.inc A mBC := fun h => h1 ⟨mBC, h, hBmBC, hCmBC⟩
  have hcA : Order3.cntL σ A = c := by
    unfold Order3.cntL
    rw [← σ.card_fixed_on_line_eq A hA mBC fBC hAmBC]
    exact hc mBC fBC
  have hf : σ.fixedPts.card = 1 + c * (c - 1) := by
    rw [Order3.card_fixedPts_eq σ hA c (fun m hm _ => hc m hm), hcA]
  have hmod : 19 ≡ c [MOD p] := by
    have := σ.card_fixed_on_line_modEq p hσ mBC fBC
    have h' := hc mBC fBC
    simp only [Order3.cnt] at h'
    rwa [h'] at this
  -- `|Fix(σ)| ≥ 4`, so `c ≥ 3`
  have h4f : 4 ≤ σ.fixedPts.card := by
    have hsub : ({A, B, C, D} : Finset P) ⊆ σ.fixedPts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [Order3.mem_fixedPts, *]
    have hcard : ({A, B, C, D} : Finset P).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hAB, hAC, hAD]),
        Finset.card_insert_of_notMem (by simp [hBC, hBD]), Finset.card_pair hCD]
    exact hcard ▸ Finset.card_le_card hsub
  have hc3 : 3 ≤ c := by
    by_contra h
    push Not at h
    interval_cases c <;> omega
  have hc19 : c ≤ 19 := hc mBC fBC ▸ Order3.cnt_le σ mBC
  have hS : pl.IsSubplane σ.fixedPts (c - 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hf]
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    · intro ℓ hℓ
      have h2' : 1 < (σ.fixedPts.filter fun x => pl.inc x ℓ).card := hℓ
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2'
      simp only [Finset.mem_filter, Order3.mem_fixedPts] at hx hy
      have := hc ℓ (σ.fixed_line_of_fixed_points hx.1 hy.1 hxy hx.2 hy.2)
      show Order3.cnt σ ℓ = c - 1 + 1
      omega
    · intro ℓ ℓ' hne' hℓ hℓ'
      have fix : ∀ m : L, 2 ≤ pl.meet σ.fixedPts m → σ.toL m = m := by
        intro m hm
        have h2' : 1 < (σ.fixedPts.filter fun x => pl.inc x m).card := hm
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2'
        simp only [Finset.mem_filter, Order3.mem_fixedPts] at hx hy
        exact σ.fixed_line_of_fixed_points hx.1 hy.1 hxy hx.2 hy.2
      obtain ⟨x, ⟨hxℓ, hxℓ'⟩, _⟩ := pl.point_on ℓ ℓ' hne'
      exact ⟨x, Order3.mem_fixedPts.mpr
        (σ.fixed_point_of_fixed_lines (fix ℓ hℓ) (fix ℓ' hℓ') hne' hxℓ hxℓ'), hxℓ, hxℓ'⟩
  -- `c ≠ 19`: otherwise every point is fixed
  have hc19' : c ≠ 19 := by
    intro h
    apply hne
    have hall : σ.fixedPts = univ := by
      apply Finset.eq_univ_of_card
      rw [hf, h, pl.card_points]
      norm_num
    ext x
    have : x ∈ σ.fixedPts := hall ▸ mem_univ x
    simpa [Order3.mem_fixedPts] using this
  refine ⟨c, ?_, hmod, hS⟩
  rcases hBruck σ.fixedPts (c - 1) hS (by omega) (by omega) with h | h
  · exfalso
    have : c - 1 ≤ 4 := by nlinarith
    interval_cases hc' : c - 1 <;> omega
  · have : c - 1 ≤ 3 := by nlinarith
    omega

/-- A fixed point `x` of `σ ≠ 1` (`σ^p = 1`, `19 mod p ≥ 4`) lies on two fixed lines with at least
`4` fixed points each, which gives a fixed quadrangle; so `Fix(σ)` is a subplane of order
`c - 1`, `c ∈ {3, 4}`, `c ≡ 19 (mod p)`. -/
theorem subplane_of_fixed_point (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (σ : Collineation pl) (p : ℕ) [Fact p.Prime] (hσ : σ.toP ^ p = 1) (hne : σ.toP ≠ 1)
    (hp4 : 4 ≤ 19 % p) (x : P) (hx : σ.toP x = x) :
    ∃ c : ℕ, (c = 3 ∨ c = 4) ∧ 19 ≡ c [MOD p] ∧ pl.IsSubplane σ.fixedPts (c - 1) := by
  -- every fixed line carries at least `4` fixed points
  have hrich : ∀ m, σ.toL m = m → 4 ≤ (σ.fixedPts.filter fun z => pl.inc z m).card := by
    intro m hm
    have h := σ.card_fixed_on_line_modEq p hσ m hm
    unfold Nat.ModEq at h
    have : (σ.fixedPts.filter fun z => pl.inc z m).card % p ≤
        (σ.fixedPts.filter fun z => pl.inc z m).card := Nat.mod_le _ _
    have e : (18 + 1) % p = 19 % p := rfl
    omega
  -- two fixed lines through `x`
  have hr : 4 ≤ (σ.fixedLines.filter fun m => pl.inc x m).card := by
    have h := pencil_modEq (by norm_num) σ p hσ x hx
    unfold Nat.ModEq at h
    have : (σ.fixedLines.filter fun m => pl.inc x m).card % p ≤
        (σ.fixedLines.filter fun m => pl.inc x m).card := Nat.mod_le _ _
    have e : (18 + 1) % p = 19 % p := rfl
    omega
  obtain ⟨m1, hm1, m2, hm2, hm12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (σ.fixedLines.filter fun m => pl.inc x m).card)
  simp only [Finset.mem_filter, Order3.mem_fixedLines] at hm1 hm2
  -- two further fixed points on each
  have two_on : ∀ m, σ.toL m = m → pl.inc x m →
      ∃ a b : P, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ σ.toP a = a ∧ σ.toP b = b ∧ pl.inc a m ∧ pl.inc b m := by
    intro m hm hxm
    have h := hrich m hm
    have h3 : 1 < ((σ.fixedPts.filter fun z => pl.inc z m).erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Order3.mem_fixedPts.mpr hx, hxm⟩)]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h3
    simp only [Finset.mem_erase, Finset.mem_filter, Order3.mem_fixedPts] at ha hb
    exact ⟨a, b, hab, ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2⟩
  obtain ⟨A, B, hAB, hAx, hBx, hA, hB, hAm, hBm⟩ := two_on m1 hm1.1 hm1.2
  obtain ⟨C, D, hCD, hCx, hDx, hC, hD, hCm, hDm⟩ := two_on m2 hm2.1 hm2.2
  -- a point of `m2` other than `x` is not on `m1`, and vice versa
  have off1 : ∀ z, pl.inc z m2 → z ≠ x → ¬ pl.inc z m1 := fun z hz2 hzx hz1 =>
    hzx (point_eq_of_two_lines pl hm12 hz1 hz2 hm1.2 hm2.2)
  have off2 : ∀ z, pl.inc z m1 → z ≠ x → ¬ pl.inc z m2 := fun z hz1 hzx hz2 =>
    hzx (point_eq_of_two_lines pl hm12 hz1 hz2 hm1.2 hm2.2)
  have hAC : A ≠ C := fun h => off2 A hAm hAx (h ▸ hCm)
  have hAD : A ≠ D := fun h => off2 A hAm hAx (h ▸ hDm)
  have hBC : B ≠ C := fun h => off2 B hBm hBx (h ▸ hCm)
  have hBD : B ≠ D := fun h => off2 B hBm hBx (h ▸ hDm)
  -- three points, two on `m`, the third off `m`, are not collinear
  have ncol : ∀ (u v w : P) (m : L), u ≠ v → pl.inc u m → pl.inc v m → ¬ pl.inc w m →
      ∀ k : L, pl.inc u k → pl.inc v k → pl.inc w k → False := by
    intro u v w m huv hu hv hw k hku hkv hkw
    exact hw ((line_eq_of_two_points pl huv hku hkv hu hv) ▸ hkw)
  exact subplane_of_quad pl hBruck σ p hσ hne hA hB hC hD hAB hAC hAD hBC hBD hCD
    (fun ⟨k, a, b, c⟩ => ncol A B C m1 hAB hAm hBm (off1 C hCm hCx) k a b c)
    (fun ⟨k, a, b, c⟩ => ncol A B D m1 hAB hAm hBm (off1 D hDm hDx) k a b c)
    (fun ⟨k, a, b, c⟩ => ncol C D A m2 hCD hCm hDm (off2 A hAm hAx) k b c a)
    (fun ⟨k, a, b, c⟩ => ncol C D B m2 hCD hCm hDm (off2 B hBm hBx) k b c a)

/-- **Proposition `prop:fixed`(d).**  A collineation `σ ≠ 1` with `σ⁵ = 1` (Bruck's theorem
assumed) fixes a subplane of order `3`; in particular exactly `13` points. -/
theorem fixed5 (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty) (σ : Collineation pl)
    (hσ : σ.toP ^ 5 = 1) (hne : σ.toP ≠ 1) : pl.IsSubplane σ.fixedPts 3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmod := σ.card_fixedPts_modEq 5 hσ
  rw [pl.card_points] at hmod
  obtain ⟨x, hx⟩ : σ.fixedPts.Nonempty := by
    rw [← Finset.card_pos]
    unfold Nat.ModEq at hmod
    by_contra h
    push Not at h
    rw [Nat.le_zero.mp h] at hmod
    norm_num at hmod
  obtain ⟨c, hc, hcm, hS⟩ := subplane_of_fixed_point pl hBruck σ 5 hσ hne (by norm_num) x
    (Order3.mem_fixedPts.mp hx)
  unfold Nat.ModEq at hcm
  rcases hc with rfl | rfl
  · norm_num at hcm
  · exact hS

/-- **Proposition `prop:fixed`(c).**  A collineation `σ ≠ 1` with `σ⁷ = 1` (Bruck's theorem
assumed) fixes no point. -/
theorem fixed7 (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty) (σ : Collineation pl)
    (hσ : σ.toP ^ 7 = 1) (hne : σ.toP ≠ 1) (x : P) : σ.toP x ≠ x := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro hx
  obtain ⟨c, hc, hcm, -⟩ := subplane_of_fixed_point pl hBruck σ 7 hσ hne (by norm_num) x hx
  unfold Nat.ModEq at hcm
  rcases hc with rfl | rfl <;> norm_num at hcm

/-- **Proposition `prop:fixed`(a), `p = 11, 13`** (Bruck's theorem assumed): no collineation of
order `11` or `13`. -/
theorem no_11_13 (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty) (σ : Collineation pl)
    (p : ℕ) [Fact p.Prime] (hp : p = 11 ∨ p = 13) (hσ : σ.toP ^ p = 1) : σ.toP = 1 := by
  by_contra hne
  have hnofix : ∀ x, σ.toP x ≠ x := by
    intro x hx
    obtain ⟨c, hc, hcm, -⟩ := subplane_of_fixed_point pl hBruck σ p hσ hne
      (by rcases hp with rfl | rfl <;> norm_num) x hx
    unfold Nat.ModEq at hcm
    rcases hp with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num at hcm
  have hmod := σ.card_fixedPts_modEq p hσ
  have h0 : σ.fixedPts.card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun x _ => hnofix x))
  rw [h0, pl.card_points] at hmod
  unfold Nat.ModEq at hmod
  rcases hp with rfl | rfl <;> norm_num at hmod

/-- **Proposition `prop:fixed`(a).**  With Hughes' theorem (`p ≠ 2`), the computer result `R:17`
(`p ≠ 17`) and Bruck's theorem as hypotheses: a collineation `σ ≠ 1` of prime order `p` has
`p ∈ {3, 5, 7, 19}`. -/
theorem prime_order_mem (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (σ : Collineation pl) (p : ℕ) [hp : Fact p.Prime] (hσ : σ.toP ^ p = 1) (hne : σ.toP ≠ 1)
    (hHughes : p ≠ 2) (h17 : p ≠ 17) : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 := by
  by_contra hcon
  rcases Nat.lt_or_ge p 20 with hlt | hge
  · have hpr := hp.out
    interval_cases p <;> first
      | omega
      | exact hne (no_11_13 pl hBruck σ 11 (Or.inl rfl) hσ)
      | exact hne (no_11_13 pl hBruck σ 13 (Or.inr rfl) hσ)
      | (norm_num at hpr)
  · exact hne (no_prime_ge_20 pl σ p hge hσ)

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

/-- **Hypothesis `h5` of `Sylow.lean`/`Hall.lean`** from Proposition `prop:fixed`(d). -/
theorem fixPts_card_5 [FaithfulSMul G P] (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (g : G) (hg : orderOf g = 5) : (fixPts g : Finset P).card = 13 := by
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  have hσ : (toColl hinc g).toP ^ 5 = 1 := by
    rw [toColl_pow, ← hg, pow_orderOf_eq_one]; ext; simp
  rw [← toColl_fixedPts hinc, (fixed5 pl hBruck (toColl hinc g) hσ (toColl_ne_one hinc hg1)).card]
  norm_num

/-- **Hypothesis `h7` of `Sylow.lean`, `Hall.lean`, `M7.lean`** from Proposition `prop:fixed`(c). -/
theorem no_fix_7 [FaithfulSMul G P] (pl : ProjectivePlane P L 18) (hBruck : pl.BruckProperty)
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (g : G) (hg : orderOf g = 7) (x : P) : g • x ≠ x := by
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  have hσ : (toColl hinc g).toP ^ 7 = 1 := by
    rw [toColl_pow, ← hg, pow_orderOf_eq_one]; ext; simp
  exact fixed7 pl hBruck (toColl hinc g) hσ (toColl_ne_one hinc hg1) x

/-- **Theorem `thm:order`** for a faithful action on a plane of order `18`.  Quoted facts as
hypotheses: Bruck's theorem, Hughes' theorem (no element of order `2`), the computer result `R:17`
(no element of order `17`), Gordon's theorem, and the existence of Hall `{p, q}`-subgroups
(Feit–Thompson and Hall).  Then `|G| = 3^a m` with `m ∈ {1, 5, 7, 19, 49, 343}`. -/
theorem thm_order_plane [Finite G] [FaithfulSMul G P] (pl : ProjectivePlane P L 18)
    (hBruck : pl.BruckProperty)
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (hHughes : ∀ g : G, orderOf g ≠ 2) (h17 : ∀ g : G, orderOf g ≠ 17)
    (hGordon : GordonProperty G P)
    (hHall : ∀ p q : ℕ, p.Prime → q.Prime → ∃ H : Subgroup G,
      Nat.card H = p ^ (Nat.card G).factorization p * q ^ (Nat.card G).factorization q) :
    ∃ a m : ℕ, Nat.card G = 3 ^ a * m ∧ m ∈ ({1, 5, 7, 19, 49, 343} : Finset ℕ) := by
  refine thm_order (by rw [pl.card_points]; norm_num) (fixPts_card_19 pl hinc) (fixPts_card_5 pl hBruck hinc)
    (no_fix_7 pl hBruck hinc) hGordon ?_ hHall
  intro p hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; exact hp.one_lt.ne hg
  have hσ : (toColl hinc g).toP ^ p = 1 := by
    rw [toColl_pow, ← hg, pow_orderOf_eq_one]; ext; simp
  exact prime_order_mem pl hBruck (toColl hinc g) p hσ (toColl_ne_one hinc hg1)
    (fun h => hHughes g (hg.trans h)) (fun h => h17 g (hg.trans h))

end Groups

end Plane18
