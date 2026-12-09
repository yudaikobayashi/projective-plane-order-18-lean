import Plane18.Groups.M7
import Plane18.Involution

/-!
# A multiplier of even order gives an involution

Notes: `plane11-work/code18/theory/o7new/NOTES.md` §1.1 and `theory/multiplier/NOTES.md`.

`τ` has prime order `p` and `g τ g⁻¹ = τ ^ k` (`k` is a *multiplier* of `τ`).  If `k` has even
multiplicative order `2m` mod `p`, then `k ^ m ≡ -1 (mod p)`, so `x = g ^ m` inverts `τ`; `x` has
even order (an element of odd order inverting `τ` would be a power of `x²`, which centralizes `τ`),
and a power of `x` has order `2`.  In a plane of order `18` there is no collineation of order `2`
(`Involution.no_involution_18`), so such a multiplier does not exist.

Group level:
* `exists_orderOf_eq_two_of_conj_inv`: `x τ x⁻¹ = τ⁻¹`, `τ² ≠ 1` ⇒ an element of order `2`;
* `exists_orderOf_eq_two_of_pow_eq_neg_one`: `orderOf τ = p`, `g τ g⁻¹ = τ ^ k`,
  `(k : ZMod p) ^ m = -1` ⇒ an element of order `2`;
* **`exists_orderOf_eq_two_of_multiplier`**: the same with `Even (orderOf (k : ZMod p))`;
* `exists_orderOf_eq_two_seven` (`k ≡ 3, 5, 6 mod 7`), `exists_orderOf_eq_two_five`
  (`k ≡ 2, 3, 4 mod 5`), `exists_orderOf_eq_two_nineteen` (`k` a non-square mod `19`; these are
  exactly the residues of even order, `even_orderOf_nineteen_iff`).

Plane level (a finite group acting faithfully on the points of a plane of order `18`):
* `no_orderOf_eq_two_18`: no element of order `2`;
* **`no_multiplier_18`**, `no_multiplier_seven_18`, `no_multiplier_five_18`,
  `no_multiplier_nineteen_18`.

Not formalised: the restriction of the multipliers of an order-`7` collineation to `{1, 2, 4}`
(`theory/multiplier/NOTES.md` §4; splitting `2 = 𝔭 𝔭̄` in `ℤ[ζ₇]` and the parity of
`v_𝔭 (det X) + v_𝔭̄ (det X) = 49`).
-/

open scoped Classical

namespace Plane18

namespace Groups

variable {G : Type*} [Group G]

/-- `g ^ i τ g⁻ⁱ = τ ^ (k ^ i)`. -/
lemma pow_conj_eq {τ g : G} {k : ℕ} (hg : g * τ * g⁻¹ = τ ^ k) (i : ℕ) :
    g ^ i * τ * (g ^ i)⁻¹ = τ ^ (k ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc g ^ (i + 1) * τ * (g ^ (i + 1))⁻¹ = g * (g ^ i * τ * (g ^ i)⁻¹) * g⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
      _ = (g * τ * g⁻¹) ^ (k ^ i) := by rw [ih, conj_pow]
      _ = τ ^ (k ^ (i + 1)) := by rw [hg, ← pow_mul, pow_succ, mul_comm]

/-- An element of finite order inverting `τ` with `τ² ≠ 1` gives an element of order `2`. -/
theorem exists_orderOf_eq_two_of_conj_inv {τ x : G} (hx : IsOfFinOrder x)
    (hinv : x * τ * x⁻¹ = τ⁻¹) (hτ : τ ^ 2 ≠ 1) : ∃ y : G, orderOf y = 2 := by
  set N := orderOf x with hN
  have hN0 : N ≠ 0 := (orderOf_pos_iff.mpr hx).ne'
  rcases Nat.even_or_odd N with ⟨s, hs⟩ | ⟨r, hr⟩
  · refine ⟨x ^ (N / 2), orderOf_pow_orderOf_div hN0 ⟨s, by omega⟩⟩
  · exfalso
    -- `x²` centralizes `τ`, and `x = (x²) ^ (r + 1)`
    have h2 : Commute (x ^ 2) τ := by
      have : x ^ 2 * τ * (x ^ 2)⁻¹ = τ := by
        calc x ^ 2 * τ * (x ^ 2)⁻¹ = x * (x * τ * x⁻¹) * x⁻¹ := by rw [pow_two, mul_inv_rev]; group
          _ = x * τ⁻¹ * x⁻¹ := by rw [hinv]
          _ = (x * τ * x⁻¹)⁻¹ := by group
          _ = τ := by rw [hinv, inv_inv]
      exact (mul_inv_eq_iff_eq_mul.mp this)
    have hx2 : x = (x ^ 2) ^ (r + 1) := by
      rw [← pow_mul, show 2 * (r + 1) = N + 1 by omega, pow_succ, hN, pow_orderOf_eq_one, one_mul]
    have hc : Commute x τ := hx2 ▸ h2.pow_left (r + 1)
    have : τ⁻¹ = τ := by rw [← hinv, hc.eq, mul_inv_cancel_right]
    exact hτ (by rw [pow_two]; nth_rw 1 [← this]; exact inv_mul_cancel τ)

/-- `g τ g⁻¹ = τ ^ k` with `k ^ m ≡ -1 (mod p)` gives an element of order `2`. -/
theorem exists_orderOf_eq_two_of_pow_eq_neg_one [Finite G] {p : ℕ} [hp : Fact p.Prime] {τ g : G}
    (hτ : orderOf τ = p) {k : ℕ} (hg : g * τ * g⁻¹ = τ ^ k) {m : ℕ}
    (hm : (k : ZMod p) ^ m = -1) : ∃ y : G, orderOf y = 2 := by
  by_cases hp2 : p = 2
  · exact ⟨τ, hτ.trans hp2⟩
  have hτ2 : τ ^ 2 ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) (hτ ▸ orderOf_dvd_of_pow_eq_one h)
    have := hp.out.two_le
    omega
  refine exists_orderOf_eq_two_of_conj_inv (x := g ^ m) (isOfFinOrder_of_finite _) ?_ hτ2
  rw [pow_conj_eq hg m, eq_inv_iff_mul_eq_one, ← pow_succ, ← orderOf_dvd_iff_pow_eq_one,
    hτ, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, hm, Nat.cast_one,
    neg_add_cancel]

/-- **Multiplier of even order.**  If `τ` has prime order `p`, `g τ g⁻¹ = τ ^ k` and `k` has even
multiplicative order mod `p`, then `G` has an element of order `2`. -/
theorem exists_orderOf_eq_two_of_multiplier [Finite G] {p : ℕ} [hp : Fact p.Prime] {τ g : G}
    (hτ : orderOf τ = p) {k : ℕ} (hg : g * τ * g⁻¹ = τ ^ k)
    (hk : Even (orderOf (k : ZMod p))) : ∃ y : G, orderOf y = 2 := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h0
    have : τ ^ k = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hτ, ← ZMod.natCast_eq_zero_iff, h0]
    rw [this, mul_inv_eq_one, mul_eq_left] at hg
    have h1 := orderOf_one (G := G)
    rw [← hg, hτ] at h1
    exact hp.out.one_lt.ne' h1
  obtain ⟨m, hm⟩ := hk
  have hpos : 0 < orderOf (k : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_isUnit.mpr (Ne.isUnit hk0))
  have hsq : ((k : ZMod p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, show m * 2 = m + m by ring, ← hm, pow_orderOf_eq_one]
  have hne : (k : ZMod p) ^ m ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
  have hneg : (k : ZMod p) ^ m = -1 := (mul_self_eq_one_iff.mp (by rw [← sq]; exact hsq)).resolve_left hne
  exact exists_orderOf_eq_two_of_pow_eq_neg_one hτ hg hneg

lemma seven_pow_three :
    ∀ r ∈ ({3, 5, 6} : Finset ℕ), ((r : ℕ) : ZMod 7) ^ 3 = -1 := by
  decide

lemma five_pow_two : ((2 : ℕ) : ZMod 5) ^ 2 = -1 ∧ ((3 : ℕ) : ZMod 5) ^ 2 = -1 := by decide

lemma five_pow_two_four : ((4 : ℕ) : ZMod 5) ^ 1 = -1 := by decide

/-- `p = 7`, `k ≡ 3, 5, 6 (mod 7)` (`k ^ 3 ≡ -1`). -/
theorem exists_orderOf_eq_two_seven [Finite G] {τ g : G} (hτ : orderOf τ = 7) {k : ℕ}
    (hg : g * τ * g⁻¹ = τ ^ k) (hk : k % 7 = 3 ∨ k % 7 = 5 ∨ k % 7 = 6) :
    ∃ y : G, orderOf y = 2 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine exists_orderOf_eq_two_of_pow_eq_neg_one (m := 3) hτ hg ?_
  rw [← ZMod.natCast_mod]
  exact seven_pow_three _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

/-- `p = 5`, `k ≡ 2, 3, 4 (mod 5)` (`k ^ 2 ≡ -1` or `k ≡ -1`). -/
theorem exists_orderOf_eq_two_five [Finite G] {τ g : G} (hτ : orderOf τ = 5) {k : ℕ}
    (hg : g * τ * g⁻¹ = τ ^ k) (hk : k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) :
    ∃ y : G, orderOf y = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rcases hk with h | h | h
  · refine exists_orderOf_eq_two_of_pow_eq_neg_one (m := 2) hτ hg ?_
    rw [← ZMod.natCast_mod, h]; exact five_pow_two.1
  · refine exists_orderOf_eq_two_of_pow_eq_neg_one (m := 2) hτ hg ?_
    rw [← ZMod.natCast_mod, h]; exact five_pow_two.2
  · refine exists_orderOf_eq_two_of_pow_eq_neg_one (m := 1) hτ hg ?_
    rw [← ZMod.natCast_mod, h]; exact five_pow_two_four

lemma nineteen_pow_nine :
    ∀ r ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℕ), ((r : ℕ) : ZMod 19) ^ 9 = -1 := by
  decide

/-- `p = 19`, `k` a non-square mod `19`, i.e. `k ≡ 2, 3, 8, 10, 12, 13, 14, 15, 18` (these are
exactly the residues of even order; `k ^ 9 ≡ -1`). -/
theorem exists_orderOf_eq_two_nineteen [Finite G] {τ g : G} (hτ : orderOf τ = 19) {k : ℕ}
    (hg : g * τ * g⁻¹ = τ ^ k)
    (hk : k % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℕ)) :
    ∃ y : G, orderOf y = 2 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine exists_orderOf_eq_two_of_pow_eq_neg_one (m := 9) hτ hg ?_
  rw [← ZMod.natCast_mod]
  exact nineteen_pow_nine (k % 19) hk

/-- Mod `19`, a unit has even order iff `r ^ 9 ≠ 1`. -/
lemma even_orderOf_iff_nineteen {r : ZMod 19} (hr : r ≠ 0) :
    Even (orderOf r) ↔ r ^ 9 ≠ 1 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h18 : orderOf r ∣ 2 * 9 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hr)
  constructor
  · intro he h9
    have h := orderOf_dvd_of_pow_eq_one h9
    obtain ⟨t, ht⟩ := he
    have : (2 : ℕ) ∣ 9 := (Dvd.intro t (by omega)).trans h |>.elim (fun c hc => ⟨c, hc⟩)
    omega
  · intro h9
    by_contra he
    have ho : Odd (orderOf r) := Nat.not_even_iff_odd.mp he
    have hc : Nat.Coprime (orderOf r) 2 := Nat.Coprime.symm ((Nat.coprime_two_left).mpr ho)
    exact h9 (orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left h18))

/-- The residues of even multiplicative order mod `19` are `2, 3, 8, 10, 12, 13, 14, 15, 18` (the
non-squares). -/
lemma even_orderOf_nineteen_iff (r : ZMod 19) :
    (r ≠ 0 ∧ Even (orderOf r)) ↔ r.val ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℕ) := by
  have key : ∀ r : ZMod 19,
      (r ≠ 0 ∧ r ^ 9 ≠ 1) ↔ r.val ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℕ) := by decide
  rw [← key r]
  exact ⟨fun ⟨h0, he⟩ => ⟨h0, (even_orderOf_iff_nineteen h0).mp he⟩,
    fun ⟨h0, he⟩ => ⟨h0, (even_orderOf_iff_nineteen h0).mpr he⟩⟩

/-! ### Plane of order `18` -/

variable {P L : Type*} [Fintype P] [Fintype L]

/-- A group acting faithfully on the points of a plane of order `18` has no element of order `2`
(Hughes 1957, `Involution.no_involution_18`). -/
theorem no_orderOf_eq_two_18 (pl : ProjectivePlane P L 18) [MulAction G P] [MulAction G L]
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (hfaith : ∀ g : G, (∀ x : P, g • x = x) → g = 1) (y : G) : orderOf y ≠ 2 := by
  intro hy
  have h2 : (toColl hinc y).toP ^ 2 = 1 := by
    change (MulAction.toPerm y : Equiv.Perm P) ^ 2 = 1
    rw [show (MulAction.toPerm y : Equiv.Perm P) ^ 2 = MulAction.toPermHom G P (y ^ 2) from
      (map_pow (MulAction.toPermHom G P) y 2).symm, ← hy, pow_orderOf_eq_one, map_one]
  have h1 := Involution.no_involution_18 pl (toColl hinc y) h2
  have : y = 1 := hfaith y (fun x => by
    simpa [toColl] using congrArg (fun f : Equiv.Perm P => f x) h1)
  rw [this, orderOf_one] at hy
  exact absurd hy (by norm_num)

/-- **No multiplier of even order.**  In a group acting faithfully on a plane of order `18`, an
element `τ` of prime order `p` has no multiplier `k` (`g τ g⁻¹ = τ ^ k`) of even order mod `p`. -/
theorem no_multiplier_18 [Finite G] (pl : ProjectivePlane P L 18) [MulAction G P] [MulAction G L]
    (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (hfaith : ∀ g : G, (∀ x : P, g • x = x) → g = 1) {p : ℕ} [Fact p.Prime] {τ g : G}
    (hτ : orderOf τ = p) {k : ℕ} (hg : g * τ * g⁻¹ = τ ^ k) :
    ¬ Even (orderOf (k : ZMod p)) := fun hk =>
  let ⟨y, hy⟩ := exists_orderOf_eq_two_of_multiplier hτ hg hk
  no_orderOf_eq_two_18 pl hinc hfaith y hy

/-- An element of order `7` has no multiplier `≡ 3, 5, 6 (mod 7)`: the multipliers lie in
`{1, 2, 4}`. -/
theorem no_multiplier_seven_18 [Finite G] (pl : ProjectivePlane P L 18) [MulAction G P]
    [MulAction G L] (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (hfaith : ∀ g : G, (∀ x : P, g • x = x) → g = 1) {τ g : G} (hτ : orderOf τ = 7) {k : ℕ}
    (hg : g * τ * g⁻¹ = τ ^ k) : k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 4 := by
  have hg' := hg
  by_contra h
  have hk0 : k % 7 ≠ 0 := by
    intro h0
    have : τ ^ k = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hτ]; omega
    rw [this, mul_inv_eq_one, mul_eq_left] at hg'
    rw [hg', orderOf_one] at hτ
    omega
  obtain ⟨y, hy⟩ := exists_orderOf_eq_two_seven hτ hg (by omega)
  exact no_orderOf_eq_two_18 pl hinc hfaith y hy

/-- An element of order `5` has no multiplier `≢ 0, 1 (mod 5)`. -/
theorem no_multiplier_five_18 [Finite G] (pl : ProjectivePlane P L 18) [MulAction G P]
    [MulAction G L] (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (hfaith : ∀ g : G, (∀ x : P, g • x = x) → g = 1) {τ g : G} (hτ : orderOf τ = 5) {k : ℕ}
    (hg : g * τ * g⁻¹ = τ ^ k) (hk : k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) : False :=
  let ⟨y, hy⟩ := exists_orderOf_eq_two_five hτ hg hk
  no_orderOf_eq_two_18 pl hinc hfaith y hy

/-- An element of order `19` has no multiplier that is a non-square mod `19`. -/
theorem no_multiplier_nineteen_18 [Finite G] (pl : ProjectivePlane P L 18) [MulAction G P]
    [MulAction G L] (hinc : ∀ (g : G) (x : P) (ℓ : L), pl.inc (g • x) (g • ℓ) ↔ pl.inc x ℓ)
    (hfaith : ∀ g : G, (∀ x : P, g • x = x) → g = 1) {τ g : G} (hτ : orderOf τ = 19) {k : ℕ}
    (hg : g * τ * g⁻¹ = τ ^ k)
    (hk : k % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℕ)) : False :=
  let ⟨y, hy⟩ := exists_orderOf_eq_two_nineteen hτ hg hk
  no_orderOf_eq_two_18 pl hinc hfaith y hy

end Groups

end Plane18
