import Mathlib

/-!
# Lemma `hadel` of `small-words.tex`

Lemma `hadel`: in a projective plane of order `n ≡ 2 (mod 4)`, `n > 2`, no group of
`(Q,L)`-elations has order `n/2`.  For `n = 18` every group of `(Q,L)`-elations has order `1`
or `3`.

The projective plane and the elation group are not modelled here; their geometric properties
enter as explicit hypotheses.

* **(a) Hadamard core** (general `n`).
  - `four_dvd_card_of_three`: three pairwise orthogonal `±1` vectors indexed by `κ` force
    `4 ∣ |κ|`.  Proof: `∑ (u+v)(u+w) = |κ|`, and every term is `0` or `4`.
  - `four_dvd_card_of_orthogonal`: at least three pairwise orthogonal `±1` rows force
    `4 ∣ |κ|`; `not_hadamard`: no `n × n` `±1` matrix with pairwise orthogonal rows when
    `n ≡ 2 (mod 4)`, `n > 2`; `not_hadamard_18`.
* **(b) The combinatorial step.**
  - `sum_mul_eq_zero_of_agree`: two `±1` vectors agreeing in exactly half of the coordinates
    have inner product `0`;
  - `two_mul_card_orbit`: a group of order `n/2` acting with trivial stabilizers on `n` lines
    has orbits of length `n/2` (the orbits `Λ_Y^1`, `Λ_Y^2`);
  - `sum_mul_eq_zero_of_transversal`: the counting `v_X · v_Y = 0`.  The points `p` of
    `λ ∖ {X}` (type `Pt`) are in bijection with the index set (`q p = Qp`) and with the lines
    through `Y` other than `L` (`r p = Yp`); `c p = ±1` is the `E`-orbit of `p` on `Qp ∖ {Q}`,
    `s μ = ±1` the orbit of a line `μ ∋ Y`.  The hypotheses are `c p = v_X (q p)` (as
    `λ ∈ Λ_X^1`), `c p = s (r p) * v_Y (q p)` (definition of `v_Y`), and `∑ s = 0`
    (`|Λ_Y^1| = |Λ_Y^2|`);
  - `false_of_elation_vectors`: the whole lemma from the vectors `v_X` and the data of the
    previous item for every pair `X ≠ Y` (packed in `AgreementData`).
* **(c) The case `n = 18`** (`eq_one_or_three`, `card_eq_one_or_three`): an odd divisor of `18`
  other than `9` is `1` or `3`.

**Assumed (not formalized):** the plane geometry: the construction of `v_X` from the orbits
`Λ_X^i`, `P_m^i`, the bijections `λ ∖ {X} → {m ∋ Q, m ≠ L}` and `λ ∖ {X} → {μ ∋ Y, μ ≠ L}`,
the semiregularity of the elation group, and (for (c)) that its order divides `18` and is odd.
-/

open Finset Function

namespace Plane18

namespace Hadel

/-! ### (a) The Hadamard core -/

lemma four_dvd_term {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : (4 : ℤ) ∣ (a + b) * (a + c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

/-- Three pairwise orthogonal `±1` vectors indexed by `κ` force `4 ∣ |κ|`. -/
theorem four_dvd_card_of_three {κ : Type*} [Fintype κ] (u v w : κ → ℤ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1)
    (hw : ∀ i, w i = 1 ∨ w i = -1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0) :
    4 ∣ Fintype.card κ := by
  have hsq : ∀ i, u i * u i = 1 := by
    intro i; rcases hu i with h | h <;> simp [h]
  have hterm : ∀ i, (u i + v i) * (u i + w i) = 1 + u i * w i + u i * v i + v i * w i := by
    intro i; linear_combination hsq i
  have key : ∑ i, (u i + v i) * (u i + w i) = Fintype.card κ := by
    simp only [hterm, sum_add_distrib, huv, huw, hvw]
    simp
  have h4 : (4 : ℤ) ∣ (Fintype.card κ : ℤ) := by
    rw [← key]
    exact Finset.dvd_sum fun i _ => four_dvd_term (hu i) (hv i) (hw i)
  exact_mod_cast h4

/-- At least three pairwise orthogonal `±1` rows `H i : κ → ℤ` force `4 ∣ |κ|`. -/
theorem four_dvd_card_of_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hι : 2 < Fintype.card ι) (H : ι → κ → ℤ) (hsign : ∀ i j, H i j = 1 ∨ H i j = -1)
    (horth : ∀ i k, i ≠ k → ∑ j, H i j * H k j = 0) : 4 ∣ Fintype.card κ := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hι
  exact four_dvd_card_of_three (H a) (H b) (H c) (hsign a) (hsign b) (hsign c)
    (horth a b hab) (horth a c hac) (horth b c hbc)

/-- **Hadamard core.**  There is no `n × n` matrix with entries `±1` and pairwise orthogonal rows
when `n ≡ 2 (mod 4)` and `n > 2`. -/
theorem not_hadamard {n : ℕ} (hn4 : n % 4 = 2) (hn : 2 < n) (H : Fin n → Fin n → ℤ)
    (hsign : ∀ i j, H i j = 1 ∨ H i j = -1)
    (horth : ∀ i k, i ≠ k → ∑ j, H i j * H k j = 0) : False := by
  have h := four_dvd_card_of_orthogonal (by simpa using hn) H hsign horth
  rw [Fintype.card_fin] at h
  omega

/-- The matrix form: no `±1` matrix `H` of order `n ≡ 2 (mod 4)`, `n > 2`, has `H Hᵀ = n I`. -/
theorem not_hadamard_matrix {n : ℕ} (hn4 : n % 4 = 2) (hn : 2 < n) (H : Matrix (Fin n) (Fin n) ℤ)
    (hsign : ∀ i j, H i j = 1 ∨ H i j = -1) (hH : H * H.transpose = (n : ℤ) • 1) : False := by
  refine not_hadamard hn4 hn H hsign fun i k hik => ?_
  have := congrFun (congrFun hH i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, hik] using this

theorem not_hadamard_18 (H : Fin 18 → Fin 18 → ℤ) (hsign : ∀ i j, H i j = 1 ∨ H i j = -1)
    (horth : ∀ i k, i ≠ k → ∑ j, H i j * H k j = 0) : False :=
  not_hadamard (by norm_num) (by norm_num) H hsign horth

/-! ### (b) The combinatorial step -/

/-- Two `±1` vectors agreeing in exactly half of the coordinates are orthogonal. -/
theorem sum_mul_eq_zero_of_agree {κ : Type*} [Fintype κ] (u v : κ → ℤ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1)
    (h : 2 * #{i | u i = v i} = Fintype.card κ) : ∑ i, u i * v i = 0 := by
  classical
  have hterm : ∀ i, u i * v i = 2 * (if u i = v i then 1 else 0) - 1 := by
    intro i
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]
  have hb : ∑ i, (if u i = v i then (1 : ℤ) else 0) = (#{i | u i = v i} : ℕ) := by
    rw [Finset.sum_boole]
  simp only [hterm, sum_sub_distrib, ← mul_sum, hb]
  have h' : (2 * (#{i | u i = v i} : ℤ)) = (Fintype.card κ : ℤ) := by exact_mod_cast h
  simp [h']

/-- A `±1` labelling with exactly half of the values `+1` sums to `0`. -/
theorem sum_eq_zero_of_half {κ : Type*} [Fintype κ] (s : κ → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : 2 * #{i | s i = 1} = Fintype.card κ) :
    ∑ i, s i = 0 := by
  simpa using sum_mul_eq_zero_of_agree s (fun _ => 1) hs (fun _ => Or.inl rfl) h

/-- A group of order `n/2` acting with trivial stabilizers on a set of size `n` (the lines through
`Y` other than `L`) has orbits of length `n/2`; so each of the two orbits is half of the set. -/
theorem two_mul_card_orbit {E Λ : Type*} [Group E] [Fintype E] [MulAction E Λ] [Fintype Λ]
    (hfree : ∀ μ : Λ, MulAction.stabilizer E μ = ⊥)
    (hcard : 2 * Fintype.card E = Fintype.card Λ) (μ : Λ) :
    2 * Nat.card (MulAction.orbit E μ) = Fintype.card Λ := by
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, hfree μ, Subgroup.index_bot, Nat.card_eq_fintype_card, hcard]

/-- The labelling `s μ = +1` on one orbit `Λ_Y^1` and `-1` off it sums to `0` when the orbit has
half the size. -/
theorem sum_orbit_label_eq_zero {Λ : Type*} [Fintype Λ] (O : Set Λ) [DecidablePred (· ∈ O)]
    (hO : 2 * Nat.card O = Fintype.card Λ) :
    ∑ μ, (if μ ∈ O then (1 : ℤ) else -1) = 0 := by
  classical
  refine sum_eq_zero_of_half _ (fun μ => by split_ifs <;> simp) ?_
  have : #{μ | (if μ ∈ O then (1 : ℤ) else -1) = 1} = Nat.card O := by
    rw [Nat.card_eq_card_toFinset]
    congr 1
    ext μ
    by_cases h : μ ∈ O <;> simp [h]
  rw [this, hO]

/-- **The counting `v_X · v_Y = 0`.**
`Pt` are the points of `λ ∖ {X}` for a line `λ ∈ Λ_X^1`; `q p = Qp` (a bijection onto the index
set `M` of lines through `Q` other than `L`), `r p = Yp` (a bijection onto the lines `LY` through
`Y` other than `L`).  `c p = ±1` records the `E`-orbit of `p` in `Qp ∖ {Q}`, `s μ = ±1` the
`E`-orbit of `μ ∋ Y`.  Then `λ ∈ Λ_X^1` gives `c p = v_X (Qp)`, the definition of `v_Y` gives
`c p = s (Yp) * v_Y (Qp)`, and `|Λ_Y^1| = |Λ_Y^2|` gives `∑ s = 0`. -/
theorem sum_mul_eq_zero_of_transversal {M Pt LY : Type*} [Fintype M] [Fintype Pt] [Fintype LY]
    (vX vY : M → ℤ) (hvY : ∀ m, vY m = 1 ∨ vY m = -1)
    (q : Pt → M) (hq : Bijective q) (r : Pt → LY) (hr : Bijective r)
    (c : Pt → ℤ) (s : LY → ℤ)
    (hX : ∀ p, c p = vX (q p)) (hY : ∀ p, c p = s (r p) * vY (q p))
    (hs : ∑ μ, s μ = 0) : ∑ m, vX m * vY m = 0 := by
  have hsq : ∀ m, vY m * vY m = 1 := by
    intro m; rcases hvY m with h | h <;> simp [h]
  rw [← hq.sum_comp (fun m => vX m * vY m)]
  have : ∀ p, vX (q p) * vY (q p) = s (r p) := by
    intro p
    rw [← hX p, hY p, mul_assoc, hsq, mul_one]
  simp only [this]
  rw [hr.sum_comp s, hs]

/-- The data of the counting argument for one pair `X ≠ Y` (with a line `λ ∈ Λ_X^1`). -/
structure AgreementData {M : Type*} (vX vY : M → ℤ) where
  /-- the points of `λ ∖ {X}` -/
  Pt : Type
  /-- the lines through `Y` other than `L` -/
  LY : Type
  [fPt : Fintype Pt]
  [fLY : Fintype LY]
  /-- `p ↦ Qp` -/
  q : Pt → M
  hq : Bijective q
  /-- `p ↦ Yp` -/
  r : Pt → LY
  hr : Bijective r
  /-- orbit label of a point `p` on `Qp ∖ {Q}` -/
  c : Pt → ℤ
  /-- orbit label of a line through `Y` -/
  s : LY → ℤ
  hX : ∀ p, c p = vX (q p)
  hY : ∀ p, c p = s (r p) * vY (q p)
  hs_sign : ∀ μ, s μ = 1 ∨ s μ = -1
  hs_half : 2 * ((@Finset.univ LY fLY).filter (fun μ => s μ = 1)).card = @Fintype.card LY fLY

theorem AgreementData.orthogonal {M : Type*} [Fintype M] {vX vY : M → ℤ}
    (hvY : ∀ m, vY m = 1 ∨ vY m = -1) (D : AgreementData vX vY) : ∑ m, vX m * vY m = 0 := by
  let := D.fPt
  let := D.fLY
  exact sum_mul_eq_zero_of_transversal vX vY hvY D.q D.hq D.r D.hr D.c D.s D.hX D.hY
    (sum_eq_zero_of_half D.s D.hs_sign D.hs_half)

/-- **Lemma `hadel`.**  `v X : M → ℤ` (for `X ∈ L ∖ {Q}`, `|L ∖ {Q}| = n`) are `±1` vectors
indexed by the `n` lines through `Q` other than `L`, and for every `X ≠ Y` the data of the
counting argument exist.  Then `n ≡ 2 (mod 4)`, `n > 2` is impossible. -/
theorem false_of_elation_vectors {ι M : Type*} [Fintype ι] [Fintype M] {n : ℕ}
    (hn4 : n % 4 = 2) (hn : 2 < n) (hι : Fintype.card ι = n) (hM : Fintype.card M = n)
    (v : ι → M → ℤ) (hv : ∀ X m, v X m = 1 ∨ v X m = -1)
    (hdata : ∀ X Y, X ≠ Y → Nonempty (AgreementData (v X) (v Y))) : False := by
  have h := four_dvd_card_of_orthogonal (by omega) v hv
    fun X Y hXY => (hdata X Y hXY).some.orthogonal (hv Y)
  omega

theorem false_of_elation_vectors_18 {ι M : Type*} [Fintype ι] [Fintype M]
    (hι : Fintype.card ι = 18) (hM : Fintype.card M = 18)
    (v : ι → M → ℤ) (hv : ∀ X m, v X m = 1 ∨ v X m = -1)
    (hdata : ∀ X Y, X ≠ Y → Nonempty (AgreementData (v X) (v Y))) : False :=
  false_of_elation_vectors (by norm_num) (by norm_num) hι hM v hv hdata

/-! ### (c) The case `n = 18` -/

/-- An odd divisor of `18` other than `9` is `1` or `3`. -/
theorem eq_one_or_three {d : ℕ} (hd : d ∣ 18) (hodd : Odd d) (h9 : d ≠ 9) : d = 1 ∨ d = 3 := by
  have hle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hd
  interval_cases d <;> simp_all <;> contradiction

/-- **Lemma `hadel`, `n = 18`.**  A group of `(Q,L)`-elations has order dividing `18` (it is
semiregular on `m ∖ {Q}`) and odd (`|Aut Π|` is odd); by the main statement its order is not
`9 = 18/2`.  Hence its order is `1` or `3`. -/
theorem card_eq_one_or_three (E : Type*) [Group E] (hd : Nat.card E ∣ 18)
    (hodd : Odd (Nat.card E)) (h9 : Nat.card E ≠ 18 / 2) :
    Nat.card E = 1 ∨ Nat.card E = 3 :=
  eq_one_or_three hd hodd h9

end Hadel

end Plane18
