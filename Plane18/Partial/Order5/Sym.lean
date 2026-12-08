import Plane18.Partial.Order5.CoisGen

/-!
# Order-5 collineations: Theorem `o5sym`

Paper `plane18-collineation-groups/paper/main.tex`, Theorem `o5sym`.

## Nilpotent endomorphisms

For `ν : M → M` let `d i = dim (ker ν ⊓ range ν^i)`; then `dim range ν^i = dim range ν^(i+1) + d i`,
`d` is antitone, and if `ν^n = 0` then `dim M = ∑_{i<n} d i ≤ n · dim ker ν`. (`d i` is the number
of Jordan blocks of length `> i`; no Jordan theory is used.)
-/

open Finset Module

set_option linter.unusedSectionVars false

namespace Plane18
namespace Order5
namespace Sym

section Nil

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

lemma finrank_map_add_finrank_inf_ker (f : M →ₗ[K] M) (T : Submodule K M) :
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

end OneBlock

end Sym
end Order5
end Plane18
