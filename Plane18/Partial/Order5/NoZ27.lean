import Mathlib

/-!
# Order-5 collineations, case S1: no automorphism of order 27 acts on the words

Working notes `code18/theory/s1hand/NOTES.md`, Step 2. The automorphisms of the word system `F`
(27 words in `𝔽₃^13`, coordinates the 13 lines of `π₀ = PG(2,3)`) lie in `S₃ ≀ PGL(3,3)`:
the kernel of the projection to `PGL(3,3)` is `S₃^13` (exponent 6), and every element of
`PGL(3,3)` has 3-part of order at most 3. Hence the 3-part of every element order is at most 9,
and `ℤ/27` cannot act faithfully.

* `NoZ27.not_27_dvd_orderOf_of_pow_mem` : if `g ^ k ∈ N`, `9 ∤ k` and `N` has exponent dividing 6,
  then `27 ∤ orderOf g`.
* `NoZ27.not_9_dvd_orderOf` : in a group where `h ^ 9 = 1 → h ^ 3 = 1`, no element of finite
  order has order divisible by 9.
* `NoZ27.not_27_dvd_orderOf` : `f : G →* H`, `ker f` of exponent dividing 6, `H` with
  `h ^ 9 = 1 → h ^ 3 = 1`, `G` finite: `27 ∤ orderOf g`.
* `NoZ27.no_faithful_Z27` : then there is no injective `Multiplicative (ZMod 27) →* G`.
* `NoZ27.perm3_pow_six`, `NoZ27.pi_perm3_pow_six` : `S₃^ι` has exponent dividing 6.
* `NoZ27.matrix_pow_three_of_pow_nine` : a `3 × 3` matrix over `𝔽₃` with `A ^ 9 = 1` has
  `A ^ 3 = 1` (`(A - 1)^9 = A^9 - 1 = 0`, a nilpotent `3 × 3` matrix cubes to `0`,
  `(A - 1)^3 = A^3 - 1`).
* `NoZ27.PGL33` : `GL(3,3)` modulo the scalars; `NoZ27.PGL33.pow_three_of_pow_nine`.
* `NoZ27.wreath_no_order27` : the assembled statement for `G →* PGL(3,3)` with kernel of
  exponent dividing 6 (e.g. a subgroup of `S₃ ≀ PGL(3,3)` with kernel inside `S₃^13`).
-/

namespace NoZ27

section Abstract

variable {G : Type*} [Group G]

/-- If `g ^ k ∈ N` with `9 ∤ k`, and every element of `N` satisfies `n ^ 6 = 1`, then
`27 ∤ orderOf g`. -/
theorem not_27_dvd_orderOf_of_pow_mem (N : Subgroup G) (hN : ∀ n ∈ N, n ^ 6 = 1) (g : G)
    (k : ℕ) (hk : g ^ k ∈ N) (h9 : ¬ 9 ∣ k) : ¬ 27 ∣ orderOf g := by
  have h1 : g ^ (k * 6) = 1 := by rw [pow_mul]; exact hN _ hk
  have h2 : orderOf g ∣ k * 6 := orderOf_dvd_of_pow_eq_one h1
  intro h27
  exact h9 (by have := dvd_trans h27 h2; omega)

/-- In a group in which `h ^ 9 = 1` forces `h ^ 3 = 1`, no element of finite order has order
divisible by `9`. -/
theorem not_9_dvd_orderOf {H : Type*} [Group H] (hH : ∀ h : H, h ^ 9 = 1 → h ^ 3 = 1)
    (h : H) (hfin : 0 < orderOf h) : ¬ 9 ∣ orderOf h := by
  rintro ⟨m, hm⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm; omega
    · exact h0
  have h9 : (h ^ m) ^ 9 = 1 := by
    rw [← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one]
  have h3 := hH _ h9
  rw [← pow_mul] at h3
  have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h3)
  omega

/-- The abstract core: a finite group `G` mapping to `H` (whose elements have 3-part of order
`≤ 3`) with kernel of exponent dividing `6` has no element of order divisible by `27`. -/
theorem not_27_dvd_orderOf [Finite G] {H : Type*} [Group H] (f : G →* H)
    (hH : ∀ h : H, h ^ 9 = 1 → h ^ 3 = 1) (hN : ∀ n ∈ f.ker, n ^ 6 = 1) (g : G) :
    ¬ 27 ∣ orderOf g := by
  have hpos : 0 < orderOf (f g) :=
    Nat.pos_of_ne_zero fun h0 => by
      have : orderOf g ≠ 0 := (orderOf_pos g).ne'
      exact this (Nat.eq_zero_of_zero_dvd (h0 ▸ orderOf_map_dvd f g))
  refine not_27_dvd_orderOf_of_pow_mem f.ker hN g (orderOf (f g)) ?_ (not_9_dvd_orderOf hH _ hpos)
  rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]

/-- Hence `ℤ/27` has no faithful action through such a `G`. -/
theorem no_faithful_Z27 [Finite G] {H : Type*} [Group H] (f : G →* H)
    (hH : ∀ h : H, h ^ 9 = 1 → h ^ 3 = 1) (hN : ∀ n ∈ f.ker, n ^ 6 = 1)
    (φ : Multiplicative (ZMod 27) →* G) : ¬ Function.Injective φ := by
  intro hφ
  have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod 27)) = 27 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have := not_27_dvd_orderOf f hH hN (φ (Multiplicative.ofAdd 1))
  rw [orderOf_injective φ hφ, h1] at this
  exact this dvd_rfl

end Abstract

/-! ### The kernel `S₃^13` -/

theorem perm3_pow_six : ∀ σ : Equiv.Perm (Fin 3), σ ^ 6 = 1 := by decide

theorem pi_perm3_pow_six {ι : Type*} (x : ι → Equiv.Perm (Fin 3)) : x ^ 6 = 1 := by
  funext i; simp [perm3_pow_six]

/-! ### `PGL(3,3)`: 3-parts of element orders are at most `3` -/

/-- Over `𝔽₃`, a `3 × 3` matrix with `A ^ 9 = 1` satisfies `A ^ 3 = 1`. -/
theorem matrix_pow_three_of_pow_nine (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) (h : A ^ 9 = 1) :
    A ^ 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hc : Commute A 1 := Commute.one_right A
  have h9 : (A - 1) ^ 9 = 0 := by
    have := sub_pow_char_pow_of_commute (p := 3) (n := 2) hc
    norm_num at this
    rw [this, h, sub_self]
  have hnil : IsNilpotent (A - 1) := ⟨9, h9⟩
  have hcp : (A - 1).charpoly = Polynomial.X ^ 3 := by
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.mp this.eq_zero
  have h3 : (A - 1) ^ 3 = 0 := by
    have := Matrix.aeval_self_charpoly (A - 1)
    rwa [hcp, map_pow, Polynomial.aeval_X] at this
  have := sub_pow_char_of_commute (p := 3) hc
  rw [h3, one_pow] at this
  exact (sub_eq_zero.mp this.symm)

/-- The scalar subgroup `{c • 1 : c ∈ 𝔽₃ˣ}` of `GL(3,3)`. -/
def scalars : Subgroup (GL (Fin 3) (ZMod 3)) :=
  (Units.map (Matrix.scalar (Fin 3) : ZMod 3 →+* Matrix (Fin 3) (Fin 3) (ZMod 3)).toMonoidHom).range

instance : (scalars).Normal where
  conj_mem := by
    rintro _ ⟨c, rfl⟩ g
    refine ⟨c, ?_⟩
    have hgs : g * (Units.map (Matrix.scalar (Fin 3) : ZMod 3 →+* Matrix (Fin 3) (Fin 3)
        (ZMod 3)).toMonoidHom c) = (Units.map (Matrix.scalar (Fin 3) : ZMod 3 →+* Matrix (Fin 3)
        (Fin 3) (ZMod 3)).toMonoidHom c) * g :=
      Units.ext (show (g : Matrix (Fin 3) (Fin 3) (ZMod 3)) * Matrix.scalar (Fin 3) (c : ZMod 3) =
        Matrix.scalar (Fin 3) (c : ZMod 3) * g from
        (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq.symm)
    rw [hgs, mul_inv_cancel_right]

/-- `PGL(3,3) = GL(3,3) / scalars`. -/
abbrev PGL33 := GL (Fin 3) (ZMod 3) ⧸ scalars

theorem scalars_sq {z : GL (Fin 3) (ZMod 3)} (hz : z ∈ scalars) : z ^ 2 = 1 := by
  obtain ⟨c, rfl⟩ := hz
  have hc : c ^ 2 = 1 := by revert c; decide
  rw [← map_pow, hc, map_one]

theorem GL_pow_three_of_pow_nine (A : GL (Fin 3) (ZMod 3)) (h : A ^ 9 = 1) : A ^ 3 = 1 := by
  ext1
  have := matrix_pow_three_of_pow_nine (A : Matrix _ _ _) (by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one])
  rw [Units.val_pow_eq_pow_val, this, Units.val_one]

theorem PGL33.pow_three_of_pow_nine (h : PGL33) (h9 : h ^ 9 = 1) : h ^ 3 = 1 := by
  induction h using QuotientGroup.induction_on with
  | H A =>
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h9 ⊢
  have h18 : (A ^ 2) ^ 9 = 1 := by
    rw [← pow_mul, show 2 * 9 = 9 * 2 by rfl, pow_mul, scalars_sq h9]
  have h6 : A ^ 6 = 1 := by
    have := GL_pow_three_of_pow_nine _ h18
    rwa [← pow_mul] at this
  have : A ^ 3 = A ^ 9 := by
    rw [show 9 = 3 + 6 by rfl, pow_add, h6, mul_one]
  rw [this]; exact h9

/-- Assembled: a finite group mapping to `PGL(3,3)` with kernel of exponent dividing `6`
(e.g. a subgroup of `S₃ ≀ PGL(3,3)`, kernel inside `S₃^13`) has no element of order divisible
by `27`, and `ℤ/27` does not embed in it. -/
theorem wreath_no_order27 {G : Type*} [Group G] [Finite G] (f : G →* PGL33)
    (hN : ∀ n ∈ f.ker, n ^ 6 = 1) :
    (∀ g : G, ¬ 27 ∣ orderOf g) ∧
      ∀ φ : Multiplicative (ZMod 27) →* G, ¬ Function.Injective φ :=
  ⟨not_27_dvd_orderOf f PGL33.pow_three_of_pow_nine hN,
    no_faithful_Z27 f PGL33.pow_three_of_pow_nine hN⟩

end NoZ27
