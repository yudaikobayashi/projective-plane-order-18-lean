import Plane18.Order3.Fixed

/-!
# Lemma `cosets9` and the count of Proposition `ord9f13`

`main.tex` of `plane18-collineation-groups`, Section `sec9`.

* **Lemma `cosets9`** (`cosets9`, any projective plane): let `g` be a collineation with `g⁹ = 1`,
  `x` a point with orbit of length `9`, and `λ` a line with `gᵏλ ≠ λ` for `3 ∤ k`.  Then `λ` does
  not contain three points `g^{e_u} x` (`u = 0, 1, 2`) with `e_u ≡ u (mod 3)`, i.e. it does not
  meet all three `⟨g³⟩`-orbits in the orbit of `x`.
* **Proposition `ord9f13`, final count** (`ord9f13_count`): twelve values `y_j ≤ 2` (Corollary
  `yle2`) in two blocks of six, each block summing to `3`, cannot have `Σ y_j² = 12`.  The
  geometric derivation of the data `y_r` (orbits of `⟨g⟩` for `g³` an elation, `|Fix(g)| = 13`)
  and Corollary `yle2` itself are not formalised here.
-/

open Finset
open scoped Classical

namespace Plane18

namespace Order3

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

lemma pow_mod_nine {α : Type*} [Monoid α] {g : α} (hg : g ^ 9 = 1) (k : ℕ) :
    g ^ k = g ^ (k % 9) := by
  conv_lhs => rw [← Nat.div_add_mod k 9, pow_add, pow_mul, hg, one_pow, one_mul]

/-- **Lemma `cosets9`.** -/
theorem cosets9 (σ : Collineation pl) (hσ : σ.toP ^ 9 = 1) {x : P}
    (horb : ∀ k : ℕ, (σ.toP ^ k) x = x → k % 9 = 0) {lam : L}
    (hlam : ∀ k : ℕ, k % 3 ≠ 0 → (σ.toL ^ k) lam ≠ lam) (e0 e1 e2 : ℕ)
    (he0 : e0 % 3 = 0) (he1 : e1 % 3 = 1) (he2 : e2 % 3 = 2)
    (h0 : pl.inc ((σ.toP ^ e0) x) lam) (h1 : pl.inc ((σ.toP ^ e1) x) lam)
    (h2 : pl.inc ((σ.toP ^ e2) x) lam) : False := by
  -- the steps `d_u ≡ e_{u+1} - e_u (mod 9)`
  set d0 := (e1 + 8 * e0) % 9 with hd0
  set d1 := (e2 + 8 * e1) % 9 with hd1
  set d2 := (e0 + 8 * e2) % 9 with hd2
  -- `g^d (g^e x) = g^{e'} x` when `d + e ≡ e' (mod 9)`
  have step : ∀ d e e' : ℕ, (d + e) % 9 = e' % 9 →
      (σ.toP ^ d) ((σ.toP ^ e) x) = (σ.toP ^ e') x := by
    intro d e e' h
    rw [← Equiv.Perm.mul_apply, ← pow_add, pow_mod_nine hσ (d + e), h, ← pow_mod_nine hσ]
  have s0 := step d0 e0 e1 (by omega)
  have s1 := step d1 e1 e2 (by omega)
  have s2 := step d2 e2 e0 (by omega)
  -- `g^d` moves every point of the orbit when `d ≢ 0 (mod 9)`
  have moves : ∀ d e : ℕ, d % 9 ≠ 0 → (σ.toP ^ d) ((σ.toP ^ e) x) ≠ (σ.toP ^ e) x := by
    intro d e hd h
    apply hd
    apply horb
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply] at h
    exact (σ.toP ^ e).injective h
  -- the image line `g^d λ` contains `g^d y` for `y ∈ λ`
  have img : ∀ (d : ℕ) (y : P), pl.inc y lam → pl.inc ((σ.toP ^ d) y) ((σ.toL ^ d) lam) :=
    fun d y hy => (inc_pow σ d y lam).mpr hy
  -- if `g^d λ` contains two distinct points of `λ`, then `g^d λ = λ`
  have same : ∀ (d : ℕ) (y z : P), y ≠ z → pl.inc y lam → pl.inc z lam →
      pl.inc y ((σ.toL ^ d) lam) → pl.inc z ((σ.toL ^ d) lam) → (σ.toL ^ d) lam = lam :=
    fun d y z hyz hy hz hy' hz' => line_eq_of_two_points pl hyz hy' hz' hy hz
  have d0m : d0 % 3 = 1 := by omega
  have d1m : d1 % 3 = 1 := by omega
  have d2m : d2 % 3 = 1 := by omega
  have hne01 : d0 ≠ d1 := by
    intro h
    have a := img d0 _ h0; rw [s0] at a
    have b := img d1 _ h1; rw [s1, ← h] at b
    have hne : (σ.toP ^ e1) x ≠ (σ.toP ^ e2) x := by
      rw [← s1]; exact (moves d1 e1 (by omega)).symm
    exact hlam d0 (by omega) (same d0 _ _ hne h1 h2 a b)
  have hne12 : d1 ≠ d2 := by
    intro h
    have a := img d1 _ h1; rw [s1] at a
    have b := img d2 _ h2; rw [s2, ← h] at b
    have hne : (σ.toP ^ e2) x ≠ (σ.toP ^ e0) x := by
      rw [← s2]; exact (moves d2 e2 (by omega)).symm
    exact hlam d1 (by omega) (same d1 _ _ hne h2 h0 a b)
  have hne02 : d0 ≠ d2 := by
    intro h
    have a := img d0 _ h0; rw [s0] at a
    have b := img d2 _ h2; rw [s2, ← h] at b
    have hne : (σ.toP ^ e1) x ≠ (σ.toP ^ e0) x := by
      rw [← s0]; exact moves d0 e0 (by omega)
    exact hlam d0 (by omega) (same d0 _ _ hne h1 h0 a b)
  -- `{d0, d1, d2} = {1, 4, 7}` has sum `12 ≢ 0 (mod 9)`
  have l0 : d0 < 9 := Nat.mod_lt _ (by norm_num)
  have l1 : d1 < 9 := Nat.mod_lt _ (by norm_num)
  have l2 : d2 < 9 := Nat.mod_lt _ (by norm_num)
  have hsum : (d0 + d1 + d2) % 9 = 0 := by
    rw [hd0, hd1, hd2]; simp only [Nat.add_mod_mod]; omega
  clear_value d0 d1 d2
  clear hd0 hd1 hd2 s0 s1 s2
  omega

/-- **Proposition `ord9f13`, the final count.**  Twelve values `y_j ≤ 2`, the first six and the
last six each summing to `3`, have `Σ y_j² ≤ 10 < 12`. -/
theorem ord9f13_count (y : Fin 12 → ℕ) (hy : ∀ j, y j ≤ 2)
    (hA : ∑ j : Fin 6, y (Fin.castAdd 6 j) = 3) (hB : ∑ j : Fin 6, y (Fin.natAdd 6 j) = 3) :
    ∑ j, y j ^ 2 ≠ 12 := by
  have block : ∀ z : Fin 6 → ℕ, (∀ j, z j ≤ 2) → ∑ j, z j = 3 → ∑ j, z j ^ 2 ≤ 5 := by
    intro z hz hs
    -- `z² ≤ 2 z` for `z ≤ 2`, and `Σ z² ≡ Σ z = 3 (mod 2)`
    have h1 : ∀ j, z j ^ 2 + z j ≤ 3 * z j := fun j => by
      have := hz j; interval_cases (z j) <;> norm_num
    have : ∑ j, (z j ^ 2 + z j) ≤ ∑ j, 3 * z j := Finset.sum_le_sum fun j _ => h1 j
    -- parity: `z² + z` is even, so `Σ z²` is odd
    have hev : 2 ∣ ∑ j, (z j ^ 2 + z j) :=
      Finset.dvd_sum fun j _ => by
        have : z j ^ 2 + z j = z j * (z j + 1) := by ring
        rw [this]; exact (Nat.even_mul_succ_self (z j)).two_dvd
    rw [Finset.sum_add_distrib, hs] at hev
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at this
    omega
  have e : ∑ j, y j ^ 2
      = ∑ j : Fin 6, y (Fin.castAdd 6 j) ^ 2 + ∑ j : Fin 6, y (Fin.natAdd 6 j) ^ 2 :=
    Fin.sum_univ_add (fun j : Fin (6 + 6) => y j ^ 2)
  have a := block _ (fun j => hy _) hA
  have b := block _ (fun j => hy _) hB
  omega

end Order3

end Plane18
