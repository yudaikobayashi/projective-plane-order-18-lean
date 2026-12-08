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

end Sym
end Order5
end Plane18
