import Plane18.Partial.Order5.CoisGen

/-!
# Order-5 collineations: Theorem `o5sym`

Paper `plane18-collineation-groups/paper/main.tex`, Theorem `o5sym` (section "The form BᵀB
modulo 3").

* Nilpotent counting (no Jordan theory): `d i = dim (ker ν ⊓ range ν^i)` is antitone,
  `dim M = ∑_{i<n} d i` if `ν^n = 0`; hence `dim M ≤ n · dim ker ν` (`finrank_le_of_pow`).
* Unipotent isometries over `𝔽₃` (`β` symmetric non-degenerate, `τ` isometry, `ν = τ - 1`):
  `top_even` (one block of maximal length `b + 1` ⇒ `b` even), `odd_of_one_block`,
  `not_two_blocks` (odd dimension ⇒ not exactly two Jordan blocks).
* `P_eq_bot_of_nine` / `P_eq_bot_of_one`: `Q = N ⊕ P` orthogonal and `τ`-invariant,
  `c(N) + c(P) ≤ c(Q)`, so `P = 0`.
* `Q = Y^⊥ / Y` (`Y^⊥ = W + W^⊥`) with the induced form, `τ`, `N = W/Y`, `P = W^⊥/Y`;
  `c(Q) ≤ c(V)`; `cois_of_nine`, `cois_of_one`.
* `τ v = v ∘ σ` for a permutation `σ` of the rows: `σ^9 = 1 ⇒ ν^9 = 0` (char 3),
  `dim ker ν ≤` number of `σ`-orbits.
* `o5sym_nine`, `o5sym_one`, `o5sym_nine_ne_13`, `o5sym_one_ne_13` (Theorem `o5sym`).
* `exists_basis_P`, `o5cois_exists`: the basis `p` of `P` taken as data in `Cois.o5cois` exists.
-/

open Finset Module

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Plane18
namespace Order5
namespace Sym

section Nil

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

lemma finrank_map_add_finrank_inf_ker {M₂ : Type*} [AddCommGroup M₂] [Module K M₂]
    (f : M →ₗ[K] M₂) (T : Submodule K M) :
    finrank K (T.map f) + finrank K ↥(LinearMap.ker f ⊓ T) = finrank K T := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict T)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  have e := Submodule.comapSubtypeEquivOfLe (inf_le_right : LinearMap.ker f ⊓ T ≤ T)
  rw [← e.finrank_eq, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]

/-- `d ν i = dim (ker ν ⊓ range ν^i)`. -/
noncomputable def d (ν : M →ₗ[K] M) (i : ℕ) : ℕ :=
  finrank K ↥(LinearMap.ker ν ⊓ LinearMap.range (ν ^ i))

lemma range_pow_succ (ν : M →ₗ[K] M) (i : ℕ) :
    LinearMap.range (ν ^ (i + 1)) = (LinearMap.range (ν ^ i)).map ν := by
  rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]

lemma finrank_range_pow (ν : M →ₗ[K] M) (i : ℕ) :
    finrank K (LinearMap.range (ν ^ i)) = finrank K (LinearMap.range (ν ^ (i + 1))) + d ν i := by
  rw [range_pow_succ, d, finrank_map_add_finrank_inf_ker]

lemma range_pow_succ_le (ν : M →ₗ[K] M) (i : ℕ) :
    LinearMap.range (ν ^ (i + 1)) ≤ LinearMap.range (ν ^ i) := by
  rw [pow_succ, Module.End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

lemma d_succ_le (ν : M →ₗ[K] M) (i : ℕ) : d ν (i + 1) ≤ d ν i :=
  Submodule.finrank_mono (inf_le_inf_left _ (range_pow_succ_le ν i))

lemma d_antitone (ν : M →ₗ[K] M) : Antitone (d ν) :=
  antitone_nat_of_succ_le (d_succ_le ν)

lemma d_zero (ν : M →ₗ[K] M) : d ν 0 = finrank K (LinearMap.ker ν) := by
  rw [d, pow_zero, Module.End.one_eq_id, LinearMap.range_id, inf_top_eq]

lemma finrank_eq_sum_d (ν : M →ₗ[K] M) (n : ℕ) :
    finrank K M = ∑ i ∈ range n, d ν i + finrank K (LinearMap.range (ν ^ n)) := by
  induction n with
  | zero =>
    rw [sum_range_zero, zero_add, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  | succ n ih => rw [ih, finrank_range_pow ν n, sum_range_succ]; ring

lemma finrank_eq_sum_d_of_pow (ν : M →ₗ[K] M) {n : ℕ} (hn : ν ^ n = 0) :
    finrank K M = ∑ i ∈ range n, d ν i := by
  rw [finrank_eq_sum_d ν n, hn, LinearMap.range_zero, finrank_bot, add_zero]

/-- `ν^n = 0` implies `dim M ≤ n · dim ker ν`. -/
theorem finrank_le_of_pow (ν : M →ₗ[K] M) {n : ℕ} (hn : ν ^ n = 0) :
    finrank K M ≤ n * finrank K (LinearMap.ker ν) := by
  rw [finrank_eq_sum_d_of_pow ν hn, ← d_zero]
  calc ∑ i ∈ range n, d ν i ≤ ∑ _i ∈ range n, d ν 0 :=
        sum_le_sum fun i _ => d_antitone ν (Nat.zero_le i)
    _ = n * d ν 0 := by rw [sum_const, card_range, smul_eq_mul]

end Nil

/-! ## Unipotent isometries

`β` a symmetric bilinear form on `M` over `𝔽₃`, `τ` an isometry, `ν = τ - 1`. -/

section Form

variable {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
  (β : LinearMap.BilinForm (ZMod 3) M) (τ : M →ₗ[ZMod 3] M)

lemma nu_apply (x : M) : (τ - 1) x = τ x - x := by
  rw [LinearMap.sub_apply, one_apply_eq_self]

lemma comm_pow (j : ℕ) (v : M) : τ (((τ - 1) ^ j) v) = ((τ - 1) ^ j) (τ v) := by
  have h : Commute τ ((τ - 1) ^ j) :=
    ((Commute.refl τ).sub_right (Commute.one_right τ)).pow_right j
  rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]

variable {β τ}

/-- `β(νx, τy) = -β(x, νy)`. -/
lemma adj (hiso : ∀ x y, β (τ x) (τ y) = β x y) (x y : M) :
    β ((τ - 1) x) (τ y) = -β x ((τ - 1) y) := by
  rw [nu_apply, nu_apply, map_sub, LinearMap.sub_apply, map_sub, hiso]
  ring

/-- `β(ν^i u, ν^j v) = (-1)^j β(ν^(i+j) u, τ^j v)`. -/
lemma move (hiso : ∀ x y, β (τ x) (τ y) = β x y) (j : ℕ) :
    ∀ (i : ℕ) (u v : M), β (((τ - 1) ^ i) u) (((τ - 1) ^ j) v) =
      (-1) ^ j * β (((τ - 1) ^ (i + j)) u) ((τ ^ j) v) := by
  induction j with
  | zero => intro i u v; simp
  | succ j ih =>
    intro i u v
    have h1 : β (((τ - 1) ^ i) u) (((τ - 1) ^ (j + 1)) v) =
        -β (((τ - 1) ^ (i + 1)) u) (((τ - 1) ^ j) (τ v)) := by
      rw [pow_succ' (τ - 1) j, mul_apply_eq_comp, pow_succ' (τ - 1) i, mul_apply_eq_comp,
        ← comm_pow, adj hiso, neg_neg]
    rw [h1, ih, pow_succ τ j, mul_apply_eq_comp, show i + 1 + j = i + (j + 1) by ring,
      pow_succ]
    ring

/-- If `ν^(b+1) = 0`, then `β(ν^b u, τ w) = β(ν^b u, w)`. -/
lemma top_tau (hiso : ∀ x y, β (τ x) (τ y) = β x y) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    (u w : M) : β (((τ - 1) ^ b) u) (τ w) = β (((τ - 1) ^ b) u) w := by
  have h := move hiso 1 b u w
  rw [pow_one, pow_one, ha, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, mul_zero,
    nu_apply, map_sub, sub_eq_zero] at h
  exact h

lemma top_tau_pow (hiso : ∀ x y, β (τ x) (τ y) = β x y) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    (u w : M) (j : ℕ) : β (((τ - 1) ^ b) u) ((τ ^ j) w) = β (((τ - 1) ^ b) u) w := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, top_tau hiso ha, ih]

/-- Pairing of `ν^i u` and `ν^j v` with `i + j = b`, `ν^(b+1) = 0`. -/
lemma pair_eq (hiso : ∀ x y, β (τ x) (τ y) = β x y) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    {i j : ℕ} (hij : i + j = b) (u v : M) :
    β (((τ - 1) ^ i) u) (((τ - 1) ^ j) v) = (-1) ^ j * β (((τ - 1) ^ b) u) v := by
  rw [move hiso j i u v, hij, top_tau_pow hiso ha]

/-- Pairing of `ν^i u` and `ν^j v` with `i + j > b`, `ν^(b+1) = 0`. -/
lemma pair_zero (hiso : ∀ x y, β (τ x) (τ y) = β x y) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    {i j : ℕ} (hij : b + 1 ≤ i + j) (u v : M) :
    β (((τ - 1) ^ i) u) (((τ - 1) ^ j) v) = 0 := by
  rw [move hiso j i u v]
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hij
  rw [hc, add_comm, pow_add, ha, mul_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
    mul_zero]

lemma pair_zero_left (hiso : ∀ x y, β (τ x) (τ y) = β x y) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    (u v : M) : β u (((τ - 1) ^ b) v) = (-1) ^ b * β (((τ - 1) ^ b) u) v := by
  have h := pair_eq hiso ha (zero_add b) u v
  rwa [pow_zero, one_apply_eq_self] at h

/-- If `ν^(b+1) = 0` and `ν^b` has rank `1` (one Jordan block of maximal length `b + 1`), then
`b` is even and some `x₀` has `β(ν^b x₀, x₀) ≠ 0`. -/
theorem top_even (hs : ∀ x y, β x y = β y x) (hiso : ∀ x y, β (τ x) (τ y) = β x y)
    (hnd : ∀ x, (∀ y, β x y = 0) → x = 0) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    (h1 : finrank (ZMod 3) (LinearMap.range ((τ - 1) ^ b)) = 1) :
    ∃ x0, β (((τ - 1) ^ b) x0) x0 ≠ 0 ∧ Even b := by
  have hne : LinearMap.range ((τ - 1) ^ b) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h1; exact absurd h1 (by norm_num)
  obtain ⟨w, ⟨x0, rfl⟩, hw⟩ := Submodule.ne_bot_iff _ |>.mp hne
  obtain ⟨y, hy⟩ : ∃ y, β (((τ - 1) ^ b) x0) y ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (hnd _ h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨((τ - 1) ^ b) x0, x0, rfl⟩ : LinearMap.range ((τ - 1) ^ b))
    (by intro h; exact hw (congrArg Subtype.val h))).mp h1 ⟨((τ - 1) ^ b) y, y, rfl⟩
  have hc' : c • ((τ - 1) ^ b) x0 = ((τ - 1) ^ b) y := congrArg Subtype.val hc
  set g := β (((τ - 1) ^ b) x0) x0 with hg
  set e : ZMod 3 := (-1) ^ b with he
  have hee : e * e = 1 := by rw [he, ← pow_add, ← two_mul, pow_mul]; norm_num
  have k1 := pair_zero_left hiso ha x0 y
  have k2 := pair_zero_left hiso ha x0 x0
  rw [← hc', map_smul, smul_eq_mul, k2] at k1
  have k3 : β (((τ - 1) ^ b) x0) y = c * g := by
    linear_combination (-e) * k1 + (c * g) * hee - β (((τ - 1) ^ b) x0) y * hee
  have hg0 : g ≠ 0 := by intro h0; rw [k3, h0, mul_zero] at hy; exact hy rfl
  refine ⟨x0, hg0, ?_⟩
  have k4 : g = e * g := by rw [← k2, hs]
  have he1 : e = 1 := by
    have : (e - 1) * g = 0 := by linear_combination -k4
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hg0
  rcases Nat.even_or_odd b with hb | hb
  · exact hb
  · rw [he, hb.neg_one_pow] at he1; exact absurd he1 (by decide)

end Form

section Blocks

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- The nilpotency index: `ν^(b+1) = 0`, `ν^b ≠ 0`. -/
lemma exists_index (ν : M →ₗ[K] M) (hn : ∃ n, ν ^ n = 0) (h0 : 0 < finrank K M) :
    ∃ b, ν ^ (b + 1) = 0 ∧ ν ^ b ≠ 0 := by
  classical
  have hf : Nat.find hn ≠ 0 := by
    intro h
    have := Nat.find_spec hn
    rw [h, pow_zero] at this
    have hM : Subsingleton M := by
      refine ⟨fun x y => ?_⟩
      have hx := LinearMap.congr_fun this x
      have hy := LinearMap.congr_fun this y
      rw [Module.End.one_eq_id, LinearMap.id_apply, LinearMap.zero_apply] at hx hy
      rw [hx, hy]
    rw [finrank_zero_of_subsingleton] at h0
    exact lt_irrefl 0 h0
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hf
  have hs := Nat.find_spec hn
  rw [hb] at hs
  exact ⟨b, hs, Nat.find_min hn (by omega)⟩

lemma d_top (ν : M →ₗ[K] M) {b : ℕ} (ha : ν ^ (b + 1) = 0) :
    d ν b = finrank K (LinearMap.range (ν ^ b)) := by
  rw [d, inf_eq_right.mpr]
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', ha, LinearMap.zero_apply]

lemma one_le_d_top (ν : M →ₗ[K] M) {b : ℕ} (ha : ν ^ (b + 1) = 0) (hb : ν ^ b ≠ 0) :
    1 ≤ d ν b := by
  rw [d_top ν ha, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact hb

end Blocks

section OneBlock

variable {M : Type*} [AddCommGroup M] [Module (ZMod 3) M] [FiniteDimensional (ZMod 3) M]
  {β : LinearMap.BilinForm (ZMod 3) M} {τ : M →ₗ[ZMod 3] M}

/-- A unipotent isometry of a non-degenerate space with one Jordan block (`dim ker ν ≤ 1`):
the dimension is odd. -/
theorem odd_of_one_block (hs : ∀ x y, β x y = β y x) (hiso : ∀ x y, β (τ x) (τ y) = β x y)
    (hnd : ∀ x, (∀ y, β x y = 0) → x = 0) (hn : ∃ n, (τ - 1) ^ n = 0)
    (hc : finrank (ZMod 3) (LinearMap.ker (τ - 1)) ≤ 1) (h0 : 0 < finrank (ZMod 3) M) :
    Odd (finrank (ZMod 3) M) := by
  obtain ⟨b, ha, hb⟩ := exists_index (τ - 1) hn h0
  have hd1 : ∀ i ∈ range (b + 1), d (τ - 1) i = 1 := by
    intro i hi
    have h1 := one_le_d_top (τ - 1) ha hb
    have h2 := d_antitone (τ - 1) (show i ≤ b by simp at hi; omega)
    have h3 := d_antitone (τ - 1) (Nat.zero_le i)
    rw [d_zero] at h3
    omega
  have hdim := finrank_eq_sum_d_of_pow (τ - 1) ha
  rw [sum_congr rfl hd1, sum_const, card_range, smul_eq_mul, mul_one] at hdim
  have htop : finrank (ZMod 3) (LinearMap.range ((τ - 1) ^ b)) = 1 := by
    rw [← d_top (τ - 1) ha]; exact hd1 b (by simp)
  obtain ⟨-, -, he⟩ := top_even hs hiso hnd ha htop
  rw [hdim]
  exact he.add_one

/-- Restriction to a `τ`-invariant subspace `S`: `ν_S^n` is `ν^n` on `S`. -/
lemma restrict_pow (S : Submodule (ZMod 3) M) (hS : ∀ x ∈ S, τ x ∈ S) (n : ℕ) (x : S) :
    ((((τ.restrict hS - 1) ^ n) x : S) : M) = ((τ - 1) ^ n) (x : M) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self, Submodule.coe_sub, LinearMap.coe_restrict_apply, nu_apply]

lemma finrank_ker_restrict_le (S : Submodule (ZMod 3) M) (hS : ∀ x ∈ S, τ x ∈ S) :
    finrank (ZMod 3) (LinearMap.ker (τ.restrict hS - 1)) ≤
      finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ S) := by
  rw [← Submodule.finrank_map_subtype_eq]
  apply Submodule.finrank_mono
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, x.property⟩
  have h := restrict_pow S hS 1 x
  rw [pow_one, pow_one, LinearMap.mem_ker.mp hx] at h
  change (τ - 1) (x : M) = 0
  rw [← h, Submodule.coe_zero]

/-- `odd_of_one_block` for a `τ`-invariant subspace `S` on which `β` is non-degenerate. -/
theorem odd_of_one_block_sub (hs : ∀ x y, β x y = β y x) (hiso : ∀ x y, β (τ x) (τ y) = β x y)
    (hn : ∃ n, (τ - 1) ^ n = 0) (S : Submodule (ZMod 3) M) (hS : ∀ x ∈ S, τ x ∈ S)
    (hndS : ∀ x ∈ S, (∀ y ∈ S, β x y = 0) → x = 0)
    (hc : finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ S) ≤ 1) (h0 : 0 < finrank (ZMod 3) S) :
    Odd (finrank (ZMod 3) S) := by
  refine odd_of_one_block (β := β.compl₁₂ S.subtype S.subtype) (τ := τ.restrict hS)
    (fun x y => hs x y) (fun x y => hiso x y) ?_ ?_
    ((finrank_ker_restrict_le S hS).trans hc) h0
  · intro x hx
    exact Subtype.ext (hndS x x.property fun y hy => hx ⟨y, hy⟩)
  · obtain ⟨n, hn⟩ := hn
    refine ⟨n, LinearMap.ext fun x => Subtype.ext ?_⟩
    rw [restrict_pow, hn]
    rfl

/-- The vectors `ν^i x₀` (`i ≤ b`) have an anti-triangular Gram matrix: if `Σ cᵢ ν^i x₀` is
orthogonal to all `ν^j x₀`, then `c = 0`. -/
lemma cyc_indep (hiso : ∀ x y, β (τ x) (τ y) = β x y) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    {x0 : M} (hg : β (((τ - 1) ^ b) x0) x0 ≠ 0) (c : Fin (b + 1) → ZMod 3)
    (hc : ∀ j : Fin (b + 1),
      ∑ i : Fin (b + 1), c i * β (((τ - 1) ^ (i : ℕ)) x0) (((τ - 1) ^ (j : ℕ)) x0) = 0) :
    c = 0 := by
  have key : ∀ n, ∀ i : Fin (b + 1), (i : ℕ) = n → c i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have h := hc ⟨b - i, by omega⟩
      rw [Finset.sum_eq_single i] at h
      · rw [pair_eq hiso ha (show (i : ℕ) + (b - i) = b by omega)] at h
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h (mul_ne_zero (pow_ne_zero _ (by decide)) hg)
      · intro k _ hk
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hlt
        · rw [ih k (by omega) k rfl, zero_mul]
        · rw [pair_zero hiso ha (show b + 1 ≤ (k : ℕ) + (b - i) by omega), mul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
  funext i
  exact key i i rfl

/-- If `v ⟂ ν^i x₀` for all `i ≤ b` and `ν^(b+1) = 0`, then `τ v ⟂ ν^i x₀` for all `i`. -/
lemma cyc_orth_tau (hiso : ∀ x y, β (τ x) (τ y) = β x y) {b : ℕ} (ha : (τ - 1) ^ (b + 1) = 0)
    (x0 v : M) (hv : ∀ i : ℕ, i ≤ b → β (((τ - 1) ^ i) x0) v = 0) (i : ℕ) :
    β (((τ - 1) ^ i) x0) (τ v) = 0 := by
  have hz : ∀ i : ℕ, b + 1 ≤ i → ((τ - 1) ^ i) x0 = 0 := by
    intro i hi
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm, pow_add, ha, mul_zero, LinearMap.zero_apply]
  have hv' : ∀ i : ℕ, β (((τ - 1) ^ i) x0) v = 0 := by
    intro i
    rcases le_or_gt i b with h | h
    · exact hv i h
    · rw [hz i h, map_zero, LinearMap.zero_apply]
  have main : ∀ m i : ℕ, b + 1 ≤ i + m → β (((τ - 1) ^ i) x0) (τ v) = 0 := by
    intro m
    induction m with
    | zero => intro i hi; rw [hz i (by omega), map_zero, LinearMap.zero_apply]
    | succ m ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 : τ v = (τ - 1) v + v := by rw [nu_apply]; abel
      have h3 := adj hiso (((τ - 1) ^ i) x0) v
      rw [← mul_apply_eq_comp, ← pow_succ', h1] at h3
      rw [h2, map_add, hv', add_zero]
      linear_combination h3
  exact main (b + 1) i (by omega)

/-- A unipotent isometry of a non-degenerate space of odd dimension over `𝔽₃` does not have
exactly two Jordan blocks. -/
theorem not_two_blocks (hs : ∀ x y, β x y = β y x) (hiso : ∀ x y, β (τ x) (τ y) = β x y)
    (hnd : ∀ x, (∀ y, β x y = 0) → x = 0) (hn : ∃ n, (τ - 1) ^ n = 0)
    (hc : finrank (ZMod 3) (LinearMap.ker (τ - 1)) = 2) (hodd : Odd (finrank (ZMod 3) M)) :
    False := by
  have h0 : 0 < finrank (ZMod 3) M := hodd.pos
  obtain ⟨b, ha, hb⟩ := exists_index (τ - 1) hn h0
  have hd0 : d (τ - 1) 0 = 2 := by rw [d_zero, hc]
  have hdb1 := one_le_d_top (τ - 1) ha hb
  have hdle : ∀ i, d (τ - 1) i ≤ 2 := fun i => hd0 ▸ d_antitone _ (Nat.zero_le i)
  have hdim := finrank_eq_sum_d_of_pow (τ - 1) ha
  have hdb : d (τ - 1) b = 1 := by
    by_contra h
    have h2 : ∀ i ∈ range (b + 1), d (τ - 1) i = 2 := fun i hi => by
      have := d_antitone (τ - 1) (show i ≤ b by simp at hi; omega)
      have := hdle i
      omega
    rw [sum_congr rfl h2, sum_const, card_range, smul_eq_mul] at hdim
    rw [hdim] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨b + 1, by ring⟩
  have hge : b + 2 ≤ finrank (ZMod 3) M := by
    rw [hdim, sum_range_succ', hd0]
    have h1 : ∀ i ∈ range b, 1 ≤ d (τ - 1) (i + 1) := fun i hi => by
      have := d_antitone (τ - 1) (show i + 1 ≤ b by simp at hi; omega)
      omega
    have h2 := sum_le_sum h1
    rw [sum_const, card_range, smul_eq_mul, mul_one] at h2
    omega
  have htop : finrank (ZMod 3) (LinearMap.range ((τ - 1) ^ b)) = 1 := by
    rw [← d_top _ ha]; exact hdb
  obtain ⟨x0, hg, heven⟩ := top_even hs hiso hnd ha htop
  let u : Fin (b + 1) → M := fun i => ((τ - 1) ^ (i : ℕ)) x0
  let U := Submodule.span (ZMod 3) (Set.range u)
  have hexp : ∀ (c : Fin (b + 1) → ZMod 3) (w : M),
      β (∑ i, c i • u i) w = ∑ i, c i * β (u i) w := by
    intro c w
    simp [map_sum, map_smul]
  have hli : LinearIndependent (ZMod 3) u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0
    have := cyc_indep hiso ha hg c (fun j => by
      rw [← hexp, hc0, map_zero, LinearMap.zero_apply])
    intro i
    rw [this]
    rfl
  have hU : finrank (ZMod 3) U = b + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hinf : U ⊓ β.orthogonal U = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hvU, hvO⟩ := Submodule.mem_inf.mp hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp hvU
    have hc0 := cyc_indep hiso ha hg c (fun j => by
      rw [← hexp, hs]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hvO) (u j) (Submodule.subset_span ⟨j, rfl⟩))
    simp [hc0]
  have hkerβ : LinearMap.ker β = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    exact (Submodule.mem_bot _).mpr (hnd x fun y => by rw [hx]; rfl)
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := β) U
  rw [hkerβ, inf_bot_eq, finrank_bot, add_zero, hU] at hsum
  have hsup : U ⊔ β.orthogonal U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq U (β.orthogonal U)
    rw [hinf, finrank_bot, hU] at this
    omega
  have hinv : ∀ v ∈ β.orthogonal U, τ v ∈ β.orthogonal U := by
    intro v hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢
    intro n hn
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp hn
    change β (∑ i, c i • u i) (τ v) = 0
    rw [hexp]
    refine sum_eq_zero fun i _ => ?_
    rw [cyc_orth_tau hiso ha x0 v
      (fun j hj => hv _ (Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩)) i, mul_zero]
  have hnd' : ∀ x ∈ β.orthogonal U, (∀ y ∈ β.orthogonal U, β x y = 0) → x = 0 := by
    intro x hx hy
    apply hnd x
    intro y
    have : y ∈ U ⊔ β.orthogonal U := hsup ▸ Submodule.mem_top
    obtain ⟨n, hn, y', hy', rfl⟩ := Submodule.mem_sup.mp this
    rw [map_add, hy y' hy', add_zero, hs]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hx n hn
  have hA : 1 ≤ finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ U) := by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    have hm : u ⟨b, by omega⟩ ∈ LinearMap.ker (τ - 1) ⊓ U := by
      refine Submodule.mem_inf.mpr ⟨?_, Submodule.subset_span ⟨_, rfl⟩⟩
      rw [LinearMap.mem_ker]
      change (τ - 1) (((τ - 1) ^ b) x0) = 0
      rw [← mul_apply_eq_comp, ← pow_succ', ha, LinearMap.zero_apply]
    rw [h, Submodule.mem_bot] at hm
    apply hg
    change β (u ⟨b, by omega⟩) x0 = 0
    rw [hm, map_zero, LinearMap.zero_apply]
  have hB : finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ β.orthogonal U) ≤ 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (τ - 1) ⊓ U)
      (LinearMap.ker (τ - 1) ⊓ β.orthogonal U)
    have h2 : (LinearMap.ker (τ - 1) ⊓ U) ⊓ (LinearMap.ker (τ - 1) ⊓ β.orthogonal U) = ⊥ := by
      rw [eq_bot_iff, ← hinf]
      intro v hv
      exact Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp (Submodule.mem_inf.mp hv).1).2,
        (Submodule.mem_inf.mp (Submodule.mem_inf.mp hv).2).2⟩
    have h3 := Submodule.finrank_mono (sup_le inf_le_left inf_le_left :
      (LinearMap.ker (τ - 1) ⊓ U) ⊔ (LinearMap.ker (τ - 1) ⊓ β.orthogonal U) ≤
        LinearMap.ker (τ - 1))
    rw [h2, finrank_bot] at h1
    omega
  have hodd' := odd_of_one_block_sub hs hiso hn (β.orthogonal U) hinv hnd' hB (by omega)
  obtain ⟨k, hk⟩ := heven
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨m', hm'⟩ := hodd'
  omega

end OneBlock

/-! ## The split `Y^⊥/Y = N ⊕ P` -/

section Split

variable {M : Type*} [AddCommGroup M] [Module (ZMod 3) M] [FiniteDimensional (ZMod 3) M]
  {β : LinearMap.BilinForm (ZMod 3) M} {τ : M →ₗ[ZMod 3] M}

lemma restrict_pow_eq_zero (S : Submodule (ZMod 3) M) (hS : ∀ x ∈ S, τ x ∈ S) {n : ℕ}
    (h : (τ - 1) ^ n = 0) : (τ.restrict hS - 1) ^ n = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [restrict_pow, h]
  rfl

lemma finrank_ker_restrict (S : Submodule (ZMod 3) M) (hS : ∀ x ∈ S, τ x ∈ S) :
    finrank (ZMod 3) (LinearMap.ker (τ.restrict hS - 1)) =
      finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ S) := by
  refine le_antisymm (finrank_ker_restrict_le S hS) ?_
  rw [← Submodule.finrank_map_subtype_eq]
  apply Submodule.finrank_mono
  intro v hv
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  refine ⟨⟨v, hv2⟩, ?_, rfl⟩
  change (τ.restrict hS - 1) ⟨v, hv2⟩ = 0
  apply Subtype.ext
  have h := restrict_pow S hS 1 ⟨v, hv2⟩
  rw [pow_one, pow_one] at h
  rw [h, Submodule.coe_zero]
  exact hv1

/-- `c(S) ≥ 1` for a non-zero invariant subspace. -/
lemma one_le_ker_inf (hn : ∃ n, (τ - 1) ^ n = 0) (S : Submodule (ZMod 3) M)
    (hS : ∀ x ∈ S, τ x ∈ S) (h0 : 0 < finrank (ZMod 3) S) :
    1 ≤ finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ S) := by
  obtain ⟨n, hn⟩ := hn
  have h := finrank_le_of_pow _ (restrict_pow_eq_zero S hS hn)
  rw [finrank_ker_restrict] at h
  rcases Nat.eq_zero_or_pos (finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ S)) with h1 | h1
  · rw [h1, mul_zero] at h; omega
  · exact h1

lemma ker_inf_add_le (N P : Submodule (ZMod 3) M) (hNP : N ⊓ P = ⊥) :
    finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ N) + finrank (ZMod 3) ↥(LinearMap.ker (τ - 1) ⊓ P) ≤
      finrank (ZMod 3) (LinearMap.ker (τ - 1)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (τ - 1) ⊓ N)
    (LinearMap.ker (τ - 1) ⊓ P)
  have h2 : (LinearMap.ker (τ - 1) ⊓ N) ⊓ (LinearMap.ker (τ - 1) ⊓ P) = ⊥ := by
    rw [eq_bot_iff, ← hNP]
    intro v hv
    exact Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp (Submodule.mem_inf.mp hv).1).2,
      (Submodule.mem_inf.mp (Submodule.mem_inf.mp hv).2).2⟩
  have h3 := Submodule.finrank_mono (sup_le inf_le_left inf_le_left :
    (LinearMap.ker (τ - 1) ⊓ N) ⊔ (LinearMap.ker (τ - 1) ⊓ P) ≤ LinearMap.ker (τ - 1))
  rw [h2, finrank_bot] at h1
  omega

/-- Core of Theorem `o5sym`, first case: `Q = N ⊕ P` orthogonal, `τ`-invariant, `ν^9 = 0`,
`c(Q) ≤ 3`, `dim N` odd and `> 9` ⇒ `P = 0`. -/
theorem P_eq_bot_of_nine (hs : ∀ x y, β x y = β y x) (hiso : ∀ x y, β (τ x) (τ y) = β x y)
    (hnd : ∀ x, (∀ y, β x y = 0) → x = 0) (h9 : (τ - 1) ^ 9 = 0)
    (hc : finrank (ZMod 3) (LinearMap.ker (τ - 1)) ≤ 3)
    (N P : Submodule (ZMod 3) M) (hN : ∀ x ∈ N, τ x ∈ N) (hP : ∀ x ∈ P, τ x ∈ P)
    (hNP : N ⊓ P = ⊥) (hsup : N ⊔ P = ⊤) (horth : ∀ x ∈ N, ∀ y ∈ P, β x y = 0)
    (hodd : Odd (finrank (ZMod 3) N)) (hgt : 9 < finrank (ZMod 3) N) : P = ⊥ := by
  have hn : ∃ n, (τ - 1) ^ n = 0 := ⟨9, h9⟩
  have hadd := ker_inf_add_le (τ := τ) N P hNP
  have hNc := finrank_le_of_pow _ (restrict_pow_eq_zero N hN h9)
  rw [finrank_ker_restrict] at hNc
  by_contra hP0
  have hP1 := one_le_ker_inf hn P hP (by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]; exact hP0)
  have hN2 : finrank (ZMod 3) (LinearMap.ker (τ.restrict hN - 1)) = 2 := by
    rw [finrank_ker_restrict]; omega
  refine not_two_blocks (β := β.compl₁₂ N.subtype N.subtype) (τ := τ.restrict hN)
    (fun x y => hs x y) (fun x y => hiso x y) ?_ ⟨9, restrict_pow_eq_zero N hN h9⟩ hN2 hodd
  intro x hx
  apply Subtype.ext
  apply hnd x
  intro y
  have : y ∈ N ⊔ P := hsup ▸ Submodule.mem_top
  obtain ⟨n, hn, p, hp, rfl⟩ := Submodule.mem_sup.mp this
  rw [map_add, horth x x.property p hp, add_zero]
  exact hx ⟨n, hn⟩

/-- Core of Theorem `o5sym`, second case: `c(Q) ≤ 1` and `N ≠ 0` ⇒ `P = 0`. -/
theorem P_eq_bot_of_one (hn : ∃ n, (τ - 1) ^ n = 0)
    (hc : finrank (ZMod 3) (LinearMap.ker (τ - 1)) ≤ 1)
    (N P : Submodule (ZMod 3) M) (hN : ∀ x ∈ N, τ x ∈ N) (hP : ∀ x ∈ P, τ x ∈ P)
    (hNP : N ⊓ P = ⊥) (h0 : 0 < finrank (ZMod 3) N) : P = ⊥ := by
  have hadd := ker_inf_add_le (τ := τ) N P hNP
  have hN1 := one_le_ker_inf hn N hN h0
  by_contra hP0
  have hP1 := one_le_ker_inf hn P hP (by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]; exact hP0)
  omega

end Split

/-! ## `V = 𝔽₃^X` with an isometry `τ` preserving `W` -/

section Inst

open Cois

variable {X : Type*} [Fintype X] [DecidableEq X] {τ : (X → ZMod 3) →ₗ[ZMod 3] (X → ZMod 3)}

omit [DecidableEq X] in
lemma tau_injective (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) : Function.Injective τ := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  ext i
  have h := hiso x (Pi.single i 1)
  rw [hx] at h
  simpa using h.symm

lemma tau_orth (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (W : Submodule (ZMod 3) (X → ZMod 3))
    (hW : ∀ w ∈ W, τ w ∈ W) : ∀ v ∈ dot3.orthogonal W, τ v ∈ dot3.orthogonal W := by
  have hmap : W.map τ = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w, hw, rfl⟩; exact hW w hw
    · exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective τ (tau_injective hiso) W)).symm
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢
  intro w hw
  rw [← hmap] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  have := hv w' hw'
  change dot3 (τ w') (τ v) = 0
  change dot3 w' v = 0 at this
  rw [dot3_apply, hiso, ← dot3_apply, this]

/-! ### The space `Q = Y^⊥ / Y` (`Y^⊥ = W + W^⊥`) -/

variable (W : Submodule (ZMod 3) (X → ZMod 3))

/-- `T = W + W^⊥ = Y^⊥`. -/
noncomputable def Tsp : Submodule (ZMod 3) (X → ZMod 3) := W ⊔ dot3.orthogonal W

/-- `Y = W ∩ W^⊥`. -/
noncomputable def Ysp : Submodule (ZMod 3) (X → ZMod 3) := W ⊓ dot3.orthogonal W

/-- `Y` inside `T`. -/
noncomputable def Yq : Submodule (ZMod 3) (Tsp W) := (Ysp W).comap (Tsp W).subtype

/-- The dot product on `T`. -/
noncomputable def betaT : LinearMap.BilinForm (ZMod 3) (Tsp W) :=
  (dot3 : LinearMap.BilinForm (ZMod 3) (X → ZMod 3)).compl₁₂ (Tsp W).subtype (Tsp W).subtype

lemma betaT_apply (s t : Tsp W) : betaT W s t = (s : X → ZMod 3) ⬝ᵥ (t : X → ZMod 3) := by
  rw [betaT, LinearMap.compl₁₂_apply, dot3_apply]
  rfl

lemma dot_Y_T {y t : X → ZMod 3} (hy : y ∈ Ysp W) (ht : t ∈ Tsp W) : y ⬝ᵥ t = 0 := by
  obtain ⟨hyW, hyO⟩ := Submodule.mem_inf.mp hy
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp ht
  rw [dotProduct_add, dotProduct_comm, orth_dot ha hyO, orth_dot hyW hc, add_zero]

lemma Yq_le_ker : Yq W ≤ LinearMap.ker (betaT W) := by
  intro y hy
  rw [LinearMap.mem_ker]
  ext t
  rw [betaT_apply, LinearMap.zero_apply]
  exact dot_Y_T W hy t.property

lemma Yq_le_ker_flip : Yq W ≤ LinearMap.ker (LinearMap.flip (betaT W)) := by
  intro y hy
  rw [LinearMap.mem_ker]
  ext t
  rw [LinearMap.flip_apply, betaT_apply, LinearMap.zero_apply, dotProduct_comm]
  exact dot_Y_T W hy t.property

/-- The induced form on `Q = T / Y`. -/
noncomputable def betaQ : LinearMap.BilinForm (ZMod 3) (Tsp W ⧸ Yq W) :=
  (betaT W).liftQ₂ (Yq W) (Yq W) (Yq_le_ker W) (Yq_le_ker_flip W)

lemma betaQ_mk (s t : Tsp W) :
    betaQ W (Submodule.Quotient.mk s) (Submodule.Quotient.mk t) =
      (s : X → ZMod 3) ⬝ᵥ (t : X → ZMod 3) := by
  rw [betaQ, LinearMap.liftQ₂_mk, betaT_apply]

lemma betaQ_symm (x y : Tsp W ⧸ Yq W) : betaQ W x y = betaQ W y x := by
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  rw [betaQ_mk, betaQ_mk, dotProduct_comm]

lemma betaQ_nondeg (x : Tsp W ⧸ Yq W) (hx : ∀ y, betaQ W x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ t =>
  rw [Submodule.Quotient.mk_eq_zero]
  have h : ∀ s ∈ Tsp W, (t : X → ZMod 3) ⬝ᵥ s = 0 := fun s hs => by
    have := hx (Submodule.Quotient.mk ⟨s, hs⟩)
    rwa [betaQ_mk] at this
  have h1 : (t : X → ZMod 3) ∈ dot3.orthogonal W := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    change dot3 w t = 0
    rw [dot3_apply, dotProduct_comm]
    exact h w (Submodule.mem_sup_left hw)
  have h2 : (t : X → ZMod 3) ∈ dot3.orthogonal (dot3.orthogonal W) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    change dot3 w t = 0
    rw [dot3_apply, dotProduct_comm]
    exact h w (Submodule.mem_sup_right hw)
  rw [orth_orth] at h2
  exact Submodule.mem_inf.mpr ⟨h2, h1⟩

variable {W}

lemma tau_T (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) :
    ∀ t ∈ Tsp W, τ t ∈ Tsp W := by
  intro t ht
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp ht
  rw [map_add]
  exact Submodule.add_mem_sup (hW a ha) (tau_orth hiso W hW c hc)

lemma tau_Yq (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) :
    Yq W ≤ (Yq W).comap (τ.restrict (tau_T hiso hW)) := by
  intro y hy
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hy
  exact Submodule.mem_inf.mpr ⟨hW _ h1, tau_orth hiso W hW _ h2⟩

/-- `τ` on `Q`. -/
noncomputable def tauQ (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) :
    (Tsp W ⧸ Yq W) →ₗ[ZMod 3] (Tsp W ⧸ Yq W) :=
  (Yq W).mapQ (Yq W) (τ.restrict (tau_T hiso hW)) (tau_Yq hiso hW)

lemma tauQ_mk (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) (t : Tsp W) :
    tauQ hiso hW (Submodule.Quotient.mk t) =
      Submodule.Quotient.mk (τ.restrict (tau_T hiso hW) t) := rfl

lemma nuQ_pow_mk (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) (n : ℕ)
    (t : Tsp W) :
    ((tauQ hiso hW - 1) ^ n) (Submodule.Quotient.mk t) =
      Submodule.Quotient.mk (((τ.restrict (tau_T hiso hW) - 1) ^ n) t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, tauQ_mk,
      ← Submodule.Quotient.mk_sub, ih, pow_succ, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self]

lemma nuQ_pow_eq_zero (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) {n : ℕ}
    (h : (τ - 1) ^ n = 0) : (tauQ hiso hW - 1) ^ n = 0 := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ t =>
  rw [nuQ_pow_mk, restrict_pow_eq_zero (Tsp W) (tau_T hiso hW) h, LinearMap.zero_apply,
    Submodule.Quotient.mk_zero, LinearMap.zero_apply]

lemma tauQ_iso (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W)
    (x y : Tsp W ⧸ Yq W) : betaQ W (tauQ hiso hW x) (tauQ hiso hW y) = betaQ W x y := by
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  rw [tauQ_mk, tauQ_mk, betaQ_mk, betaQ_mk, LinearMap.coe_restrict_apply,
    LinearMap.coe_restrict_apply, hiso]

/-- `c(Q) ≤ c(V)`. -/
lemma finrank_ker_nuQ_le (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) :
    finrank (ZMod 3) (LinearMap.ker (tauQ hiso hW - 1)) ≤
      finrank (ZMod 3) (LinearMap.ker (τ - 1)) := by
  set νT := τ.restrict (tau_T hiso hW) - 1 with hνT
  have hrange : (LinearMap.range νT).map (Yq W).mkQ ≤ LinearMap.range (tauQ hiso hW - 1) := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨Submodule.Quotient.mk t, ?_⟩
    have := nuQ_pow_mk hiso hW 1 t
    rw [pow_one, pow_one] at this
    rw [this]
    rfl
  have a := finrank_map_add_finrank_inf_ker (Yq W).mkQ (LinearMap.range νT)
  rw [Submodule.ker_mkQ] at a
  have a' := Submodule.finrank_mono (inf_le_left : Yq W ⊓ LinearMap.range νT ≤ Yq W)
  have a'' := Submodule.finrank_mono hrange
  have b := LinearMap.finrank_range_add_finrank_ker (tauQ hiso hW - 1)
  have c := Submodule.finrank_quotient_add_finrank (Yq W)
  have d := LinearMap.finrank_range_add_finrank_ker νT
  have e := finrank_ker_restrict (Tsp W) (tau_T hiso hW)
  have e' := Submodule.finrank_mono
    (inf_le_left : LinearMap.ker (τ - 1) ⊓ Tsp W ≤ LinearMap.ker (τ - 1))
  rw [← hνT] at e
  omega

variable (W)

/-- `N = W / Y` inside `Q`. -/
noncomputable def Nq : Submodule (ZMod 3) (Tsp W ⧸ Yq W) :=
  (W.comap (Tsp W).subtype).map (Yq W).mkQ

/-- `P = W^⊥ / Y` inside `Q`. -/
noncomputable def Pq : Submodule (ZMod 3) (Tsp W ⧸ Yq W) :=
  ((dot3.orthogonal W).comap (Tsp W).subtype).map (Yq W).mkQ

variable {W}

lemma Nq_inv (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) :
    ∀ x ∈ Nq W, tauQ hiso hW x ∈ Nq W := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨τ.restrict (tau_T hiso hW) t, ?_, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.coe_restrict_apply]
  exact hW _ ht

lemma Pq_inv (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W) :
    ∀ x ∈ Pq W, tauQ hiso hW x ∈ Pq W := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨τ.restrict (tau_T hiso hW) t, ?_, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.coe_restrict_apply]
  exact tau_orth hiso W hW _ ht

variable (W)

lemma NP_inf : Nq W ⊓ Pq W = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨a, ha, rfl⟩, ⟨c, hc, hac⟩⟩
  rw [Submodule.mem_bot]
  have h : c - a ∈ Yq W := by
    rw [← Submodule.Quotient.eq]
    exact hac
  have hcW : (c : X → ZMod 3) ∈ W := by
    have h1 := (Submodule.mem_inf.mp h).1
    have h2 : (c : X → ZMod 3) = (c - a : Tsp W) + (a : X → ZMod 3) := by
      rw [Submodule.coe_sub]; abel
    rw [h2]
    exact W.add_mem h1 ha
  rw [← hac, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_inf.mpr ⟨hcW, hc⟩

lemma NP_sup : Nq W ⊔ Pq W = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with
  | _ t =>
  obtain ⟨a, ha, c, hc, htac⟩ := Submodule.mem_sup.mp t.property
  have hT : ∀ v, v ∈ W → v ∈ Tsp W := fun v hv => Submodule.mem_sup_left hv
  have hT' : ∀ v, v ∈ dot3.orthogonal W → v ∈ Tsp W := fun v hv => Submodule.mem_sup_right hv
  have : t = ⟨a, hT a ha⟩ + ⟨c, hT' c hc⟩ :=
    Subtype.ext (by rw [Submodule.coe_add]; exact htac.symm)
  rw [this, Submodule.Quotient.mk_add]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem (f := (Yq W).mkQ) ?_)
    (Submodule.mem_map_of_mem (f := (Yq W).mkQ) ?_)
  · rw [Submodule.mem_comap, Submodule.subtype_apply]; exact ha
  · rw [Submodule.mem_comap, Submodule.subtype_apply]; exact hc

lemma NP_orth : ∀ x ∈ Nq W, ∀ y ∈ Pq W, betaQ W x y = 0 := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, betaQ_mk]
  exact orth_dot ha hc

lemma finrank_Nq :
    finrank (ZMod 3) (Nq W) + finrank (ZMod 3) (Ysp W) = finrank (ZMod 3) W := by
  have a := finrank_map_add_finrank_inf_ker (Yq W).mkQ (W.comap (Tsp W).subtype)
  rw [Submodule.ker_mkQ] at a
  have hY : Yq W ⊓ W.comap (Tsp W).subtype = Yq W :=
    inf_eq_left.mpr fun y hy => (Submodule.mem_inf.mp hy).1
  rw [hY] at a
  have hW : finrank (ZMod 3) (W.comap (Tsp W).subtype) = finrank (ZMod 3) W := by
    have e := Submodule.comapSubtypeEquivOfLe (le_sup_left : W ≤ Tsp W)
    exact e.finrank_eq
  have hYY : finrank (ZMod 3) (Yq W) = finrank (ZMod 3) (Ysp W) := by
    have e := Submodule.comapSubtypeEquivOfLe
      ((inf_le_left.trans le_sup_left) : Ysp W ≤ Tsp W)
    exact e.finrank_eq
  rw [hW, hYY] at a
  exact a

lemma cois_of_Pq (h : Pq W = ⊥) : dot3.orthogonal W ≤ W := by
  intro v hv
  have hT : v ∈ Tsp W := Submodule.mem_sup_right hv
  have hm : (Yq W).mkQ ⟨v, hT⟩ ∈ Pq W := by
    refine Submodule.mem_map_of_mem ?_
    rw [Submodule.mem_comap, Submodule.subtype_apply]
    exact hv
  rw [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
  exact (Submodule.mem_inf.mp hm).1

variable {W}

/-- Theorem `o5sym` for an isometry `τ` of `V = 𝔽₃^X` preserving `W`, first case:
`ν^9 = 0`, `c(V) ≤ 3`, `dim W/Y` odd and `> 9` ⇒ `W` is coisotropic. -/
theorem cois_of_nine (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W)
    (h9 : (τ - 1) ^ 9 = 0) (hc : finrank (ZMod 3) (LinearMap.ker (τ - 1)) ≤ 3)
    (hodd : Odd (finrank (ZMod 3) W - finrank (ZMod 3) (Ysp W)))
    (hgt : 9 < finrank (ZMod 3) W - finrank (ZMod 3) (Ysp W)) :
    dot3.orthogonal W ≤ W := by
  have hN := finrank_Nq W
  have hN' : finrank (ZMod 3) (Nq W) = finrank (ZMod 3) W - finrank (ZMod 3) (Ysp W) := by
    omega
  exact cois_of_Pq W (P_eq_bot_of_nine (β := betaQ W) (τ := tauQ hiso hW) (betaQ_symm W)
    (tauQ_iso hiso hW) (betaQ_nondeg W) (nuQ_pow_eq_zero hiso hW h9)
    ((finrank_ker_nuQ_le hiso hW).trans hc) (Nq W) (Pq W) (Nq_inv hiso hW) (Pq_inv hiso hW)
    (NP_inf W) (NP_sup W) (NP_orth W) (hN' ▸ hodd) (hN' ▸ hgt))

/-- Theorem `o5sym` for an isometry `τ` of `V = 𝔽₃^X` preserving `W`, second case:
`ν` nilpotent, `c(V) ≤ 1`, `W ≠ Y` ⇒ `W` is coisotropic. -/
theorem cois_of_one (hiso : ∀ x y, τ x ⬝ᵥ τ y = x ⬝ᵥ y) (hW : ∀ w ∈ W, τ w ∈ W)
    {n : ℕ} (hn : (τ - 1) ^ n = 0) (hc : finrank (ZMod 3) (LinearMap.ker (τ - 1)) ≤ 1)
    (h0 : finrank (ZMod 3) (Ysp W) < finrank (ZMod 3) W) :
    dot3.orthogonal W ≤ W := by
  have hN := finrank_Nq W
  exact cois_of_Pq W (P_eq_bot_of_one (τ := tauQ hiso hW) ⟨n, nuQ_pow_eq_zero hiso hW hn⟩
    ((finrank_ker_nuQ_le hiso hW).trans hc) (Nq W) (Pq W) (Nq_inv hiso hW) (Pq_inv hiso hW)
    (NP_inf W) (by omega))

end Inst

/-! ## `τ` from a permutation of the rows -/

section Perm

open Cois

variable {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)

/-- `τ v = v ∘ σ`. -/
noncomputable def tauP : (X → ZMod 3) →ₗ[ZMod 3] (X → ZMod 3) :=
  LinearMap.funLeft (ZMod 3) (ZMod 3) σ

lemma tauP_apply (v : X → ZMod 3) (x : X) : tauP σ v x = v (σ x) := rfl

lemma tauP_iso (v w : X → ZMod 3) : tauP σ v ⬝ᵥ tauP σ w = v ⬝ᵥ w := by
  simp only [dotProduct, tauP_apply]
  exact Equiv.sum_comp σ (fun x => v x * w x)

lemma tauP_pow_apply (n : ℕ) (v : X → ZMod 3) (x : X) :
    ((tauP σ) ^ n) v x = v ((σ ^ n) x) := by
  induction n generalizing v x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, tauP_apply, ih, pow_succ, Equiv.Perm.mul_apply]

lemma end_three_eq_zero : (3 : Module.End (ZMod 3) (X → ZMod 3)) = 0 := by
  ext v x
  simp [show (3 : ZMod 3) = 0 from rfl]

lemma sub_one_pow_three {R : Type*} [Ring R] (h3 : (3 : R) = 0) (a : R) :
    (a - 1) ^ 3 = a ^ 3 - 1 := by
  have : (a - 1) ^ 3 = a ^ 3 - 1 - 3 * (a ^ 2 - a) := by noncomm_ring
  rw [this, h3, zero_mul, sub_zero]

/-- If `σ^9 = 1` then `(τ - 1)^9 = 0`. -/
lemma nu_pow_nine (h9 : σ ^ 9 = 1) : (tauP σ - 1) ^ 9 = 0 := by
  have h3 := end_three_eq_zero (X := X)
  have e : (tauP σ - 1) ^ 9 = (tauP σ) ^ 9 - 1 := by
    rw [show 9 = 3 * 3 from rfl, pow_mul, sub_one_pow_three h3, sub_one_pow_three h3, ← pow_mul]
  rw [e, sub_eq_zero]
  refine LinearMap.ext fun v => funext fun x => ?_
  rw [tauP_pow_apply, h9, Equiv.Perm.one_apply, one_apply_eq_self]

/-- If `σ^27 = 1` then `(τ - 1)^27 = 0`. -/
lemma nu_pow_twentyseven (h27 : σ ^ 27 = 1) : (tauP σ - 1) ^ 27 = 0 := by
  have h3 := end_three_eq_zero (X := X)
  have e : (tauP σ - 1) ^ 27 = (tauP σ) ^ 27 - 1 := by
    rw [show 27 = 3 * 3 * 3 from rfl, pow_mul, pow_mul, sub_one_pow_three h3,
      sub_one_pow_three h3, sub_one_pow_three h3, ← pow_mul, ← pow_mul]
  rw [e, sub_eq_zero]
  refine LinearMap.ext fun v => funext fun x => ?_
  rw [tauP_pow_apply, h27, Equiv.Perm.one_apply, one_apply_eq_self]

/-- If every point is in the `σ`-orbit of one of `c` points, `dim ker (τ - 1) ≤ c`. -/
lemma finrank_ker_le {c : ℕ} (s : Fin c → X) (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) :
    finrank (ZMod 3) (LinearMap.ker (tauP σ - 1)) ≤ c := by
  let g := (LinearMap.funLeft (ZMod 3) (ZMod 3) s).domRestrict (LinearMap.ker (tauP σ - 1))
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hv⟩ hg
    rw [LinearMap.mem_ker] at hg hv
    rw [Submodule.mem_bot]
    have hτ : tauP σ v = v := by rw [← sub_eq_zero, ← hv]; rfl
    have hpow : ∀ n : ℕ, ((tauP σ) ^ n) v = v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_apply_eq_comp, hτ, ih]
    have hfix : ∀ (n : ℕ) (x : X), v ((σ ^ n) x) = v x := by
      intro n x
      rw [← tauP_pow_apply σ n v x, hpow]
    apply Subtype.ext
    funext x
    obtain ⟨i, n, rfl⟩ := hcyc x
    change v ((σ ^ n) (s i)) = 0
    rw [hfix]
    exact congrFun hg i
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_fintype_fun_eq_card, Fintype.card_fin] at this

end Perm

/-! ## Theorem `o5sym` -/

section Main

open Cois Mod3

variable {X E L0 : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype L0]

/-- An automorphism `(σ, ρ)` of `B` (`B (σ x) (ρ e) = B x e`) gives `τ W = W`. -/
lemma Wsp_inv (B : X → E → ℕ) (σ : Equiv.Perm X) (ρ : Equiv.Perm E)
    (hB : ∀ x e, B (σ x) (ρ e) = B x e) : ∀ w ∈ Wsp B, tauP σ w ∈ Wsp B := by
  rintro _ ⟨u, rfl⟩
  refine ⟨⟨fun e => (u : E → ZMod 3) (ρ e), ?_⟩, ?_⟩
  · change ∑ e, (u : E → ZMod 3) (ρ e) = 0
    rw [Equiv.sum_comp ρ (fun e => (u : E → ZMod 3) e)]
    exact u.property
  · funext x
    rw [tauP_apply]
    simp only [psi, LinearMap.comp_apply, Submodule.subtype_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Bz, Matrix.of_apply]
    rw [← Equiv.sum_comp ρ (fun e => ((B (σ x) e : ℕ) : ZMod 3) * (u : E → ZMod 3) e)]
    simp only [hB]

/-- `r = dim W - dim Y`. -/
lemma formRank_eq (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) :
    formRank (form B) = finrank (ZMod 3) (Wsp B) - finrank (ZMod 3) (Ysp (Wsp B)) := by
  obtain ⟨x, hspan, hind⟩ := exists_basis_mod_rad (form B) rfl
  obtain ⟨h1, h2, -⟩ := transfer f B hL hF2 hdiag x hspan hind
  have hdim := finrank_eq_of_basis_mod (Wsp B) _ (psi B ∘ x) h1
    (fun c hc => h2 c (Submodule.mem_inf.mp hc).2)
  rw [Ysp, hdim]
  omega

/-- Theorem `o5sym`, first case: `B` has an automorphism `(σ, ρ)` with `σ^9 = 1` and at most
three `σ`-orbits on the rows; if `r` is odd and `r > 9`, `W = B(1^⊥)` is coisotropic. -/
theorem o5sym_nine (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (σ : Equiv.Perm X) (ρ : Equiv.Perm E)
    (hB : ∀ x e, B (σ x) (ρ e) = B x e) (s : Fin 3 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h9 : σ ^ 9 = 1)
    (hodd : Odd (formRank (form B))) (hgt : 9 < formRank (form B)) :
    dot3.orthogonal (Wsp B) ≤ Wsp B := by
  rw [formRank_eq f B hL hF2 hdiag] at hodd hgt
  exact cois_of_nine (tauP_iso σ) (Wsp_inv B σ ρ hB) (nu_pow_nine σ h9)
    (finrank_ker_le σ s hcyc) hodd hgt

/-- Theorem `o5sym`, second case: one `σ`-orbit on the rows, `σ^27 = 1`, `r` odd. -/
theorem o5sym_one (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (σ : Equiv.Perm X) (ρ : Equiv.Perm E)
    (hB : ∀ x e, B (σ x) (ρ e) = B x e) (s : Fin 1 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h27 : σ ^ 27 = 1)
    (hodd : Odd (formRank (form B))) :
    dot3.orthogonal (Wsp B) ≤ Wsp B := by
  rw [formRank_eq f B hL hF2 hdiag] at hodd
  have := hodd.pos
  exact cois_of_one (tauP_iso σ) (Wsp_inv B σ ρ hB) (nu_pow_twentyseven σ h27)
    (finrank_ker_le σ s hcyc) (by omega)

/-- Theorem `o5sym`, "in particular" (first case): `r ≠ 13` (for `|X| = 27`). -/
theorem o5sym_nine_ne_13 (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (σ : Equiv.Perm X) (ρ : Equiv.Perm E)
    (hB : ∀ x e, B (σ x) (ρ e) = B x e) (s : Fin 3 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h9 : σ ^ 9 = 1) :
    formRank (form B) ≠ 13 := by
  intro h
  exact not_coisotropic f B hL hX hF2 hdiag h
    (o5sym_nine f B hL hF2 hdiag σ ρ hB s hcyc h9 (by rw [h]; decide) (by rw [h]; norm_num))

/-- Theorem `o5sym`, "in particular" (second case): `r ≠ 13` (for `|X| = 27`). -/
theorem o5sym_one_ne_13 (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hX : Fintype.card X = 27)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) (σ : Equiv.Perm X) (ρ : Equiv.Perm E)
    (hB : ∀ x e, B (σ x) (ρ e) = B x e) (s : Fin 1 → X)
    (hcyc : ∀ x, ∃ i n, x = (σ ^ n) (s i)) (h27 : σ ^ 27 = 1) :
    formRank (form B) ≠ 13 := by
  intro h
  exact not_coisotropic f B hL hX hF2 hdiag h
    (o5sym_one f B hL hF2 hdiag σ ρ hB s hcyc h27 (by rw [h]; decide))

end Main

/-! ## A basis of `P = W^⊥ / Y` exists (discharges the data `p` of `Cois.o5cois`) -/

section BasisP

open Cois Mod3

/-- For `Y ≤ U`, a family in `U` that is a basis of `U` modulo `Y`. -/
theorem exists_basis_mod {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U Y : Submodule K V) (hYU : Y ≤ U) :
    ∃ (s : ℕ) (z : Fin s → V), (∀ i, z i ∈ U) ∧
      Submodule.span K (Set.range z) ⊔ Y = U ∧
      ∀ c : Fin s → K, (∑ i, c i • z i) ∈ Y → c = 0 := by
  let Yc : Submodule K U := Y.comap U.subtype
  let b := Module.finBasis K (U ⧸ Yc)
  choose w hw using fun i => Submodule.Quotient.mk_surjective Yc (b i)
  have hmk : ∀ c : Fin (finrank K (U ⧸ Yc)) → K,
      Yc.mkQ (∑ i, c i • w i) = ∑ i, c i • b i := by
    intro c
    simp [map_sum, hw]
  refine ⟨_, fun i => (w i : V), fun i => (w i).property, ?_, ?_⟩
  · apply le_antisymm
    · refine sup_le ?_ hYU
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (w i).property
    · intro u hu
      let c := b.repr (Submodule.Quotient.mk ⟨u, hu⟩)
      have h1 : Submodule.Quotient.mk (p := Yc) ⟨u, hu⟩ =
          Submodule.Quotient.mk (∑ i, c i • w i) := by
        have := hmk c
        rw [Submodule.mkQ_apply] at this
        rw [this]; exact (b.sum_repr _).symm
      rw [Submodule.Quotient.eq] at h1
      have h2 : u - ∑ i, c i • (w i : V) ∈ Y := by
        have := h1
        simp only [Yc, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at this
        exact this
      have h3 : ∑ i, c i • (w i : V) ∈ Submodule.span K (Set.range fun i => (w i : V)) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have : u = ∑ i, c i • (w i : V) + (u - ∑ i, c i • (w i : V)) := by abel
      rw [this]
      exact Submodule.add_mem_sup h3 h2
  · intro c hc
    have h1 : (∑ i, c i • w i) ∈ Yc := by
      simp only [Yc, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sum,
        Submodule.coe_smul]
      exact hc
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hmk] at h1
    exact funext fun i => (Fintype.linearIndependent_iff.mp b.linearIndependent) c h1 i

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A basis `p` of `P = W^⊥ / Y` in the form required by `Cois.hyperbolic_gen`. -/
theorem exists_basis_P (W : Submodule (ZMod 3) (X → ZMod 3)) :
    ∃ (s : ℕ) (p : Fin s → X → ZMod 3), (∀ i, p i ∈ dot3.orthogonal W) ∧
      Submodule.span (ZMod 3) (Set.range p) ⊔ (W ⊓ dot3.orthogonal W) = dot3.orthogonal W ∧
      ∀ c : Fin s → ZMod 3, (∑ i, c i • p i) ∈ W → c = 0 := by
  obtain ⟨s, p, hp, hspan, hind⟩ := exists_basis_mod (dot3.orthogonal W) (W ⊓ dot3.orthogonal W)
    inf_le_right
  refine ⟨s, p, hp, hspan, fun c hc => hind c (Submodule.mem_inf.mpr ⟨hc, ?_⟩)⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hp i)

variable {E L0 : Type*} [Fintype E] [DecidableEq E] [Fintype L0]

/-- Lemma `o5cois` without the data `p`: there is a basis `p` of `P` with
`|X| = r + dim P + 2k` and `disc G|_{1^⊥} = (-1)^k disc P`. -/
theorem o5cois_exists (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) {m : ℕ} (x : Fin m → Mod3.onePerp E)
    (hspan : Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (Mod3.form B) = ⊤)
    (hind : ∀ c : Fin m → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (Mod3.form B) → c = 0) :
    ∃ (s : ℕ) (p : Fin s → X → ZMod 3), (∀ i, p i ∈ dot3.orthogonal (Wsp B)) ∧
      Fintype.card X = m + s + 2 * finrank (ZMod 3) ↥(Wsp B ⊓ dot3.orthogonal (Wsp B)) ∧
      (Mod3.gram (Mod3.form B) x).det =
        (-1) ^ finrank (ZMod 3) ↥(Wsp B ⊓ dot3.orthogonal (Wsp B)) *
          (Mod3.gram dot3 p).det := by
  obtain ⟨s, p, hp, hspanp, hindp⟩ := exists_basis_P (Wsp B)
  exact ⟨s, p, hp, o5cois f B hL hF2 hdiag x hspan hind p hp hspanp hindp⟩

end BasisP

end Sym
end Order5
end Plane18
