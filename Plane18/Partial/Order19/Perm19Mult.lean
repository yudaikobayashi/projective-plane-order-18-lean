import Plane18.Partial.Order19.Perm19

/-!
# Multipliers in the permutation model (paper, Proposition `prop:perm19` (b))

In the model of `Perm19.lean` (points `Pt p α`, lines `Ln p α`, incidence `inc π`, collineation
`σ = (sigP 1, sigL 1)`), a pair of permutations `(a_P, a_L)` preserving incidence with
`a σ = σ^μ a` exists if and only if there are `φ, ψ ∈ Sym(α)` with `π_{μx} ψ = φ π_x` for all
`x ≠ 0`.

* `alphaP`, `alphaL`, `alpha_inc`, `alpha_comm`: the "if" part (explicit `α`).
* `exists_phi_psi`: the "only if" part. The proof follows the paper: `α` fixes `P` and `ℓ`
  (the only fixed point and line of `σ^μ`), maps `ℓ_0` to some `ℓ_s`, the points `(0, k)` to
  `(s, φ k)` and the lines `L_{j,0}` to `L_{ψ j, s}`; then `α (c, k) = (s + μ c, φ k)` and the
  incidence `(x, π_x j) ∈ L_{j,0}` gives `π_{μx} ψ = φ π_x`. (The paper first composes with a
  power of `σ` to get `s = 0`; here `s` is kept and cancels.)

`σ^μ` is `sigP μ` (`sigP_pow` in `Perm19.lean`: `(sigP 1)^k = sigP k`). No hypothesis on the
`T_δ` is needed for either direction.
-/

open Equiv Finset
open scoped Classical

namespace Plane18.Order19

variable {p : ℕ} {α : Type*}

@[simp] theorem sigP_none (s : ZMod p) : sigP (α := α) s none = none := rfl
@[simp] theorem sigP_inl (s c : ZMod p) : sigP (α := α) s (some (.inl c)) = some (.inl (c + s)) :=
  rfl
@[simp] theorem sigP_inr (s c : ZMod p) (k : α) :
    sigP s (some (.inr (c, k))) = some (.inr (c + s, k)) := rfl
@[simp] theorem sigL_none (s : ZMod p) : sigL (α := α) s none = none := rfl
@[simp] theorem sigL_inl (s c : ZMod p) : sigL (α := α) s (some (.inl c)) = some (.inl (c + s)) :=
  rfl
@[simp] theorem sigL_inr (s t : ZMod p) (j : α) :
    sigL s (some (.inr (j, t))) = some (.inr (j, t + s)) := rfl

section If

variable [Fact p.Prime] (π : ZMod p → Perm α) {μ : ZMod p} (hμ : μ ≠ 0) (φ ψ : Perm α)

theorem mulLeft₀_apply' (c : ZMod p) : Equiv.mulLeft₀ μ hμ c = μ * c := rfl

/-- `α` on points: `P ↦ P`, `ℓ_c ↦ ℓ_{μc}`, `(c, k) ↦ (μc, φ k)`. -/
def alphaP : Perm (Pt p α) :=
  optionCongr (sumCongr (Equiv.mulLeft₀ μ hμ) (prodCongr (Equiv.mulLeft₀ μ hμ) φ))

/-- `α` on lines: `ℓ ↦ ℓ`, `m_c ↦ m_{μc}`, `L_{j,t} ↦ L_{ψ j, μt}`. -/
def alphaL : Perm (Ln p α) :=
  optionCongr (sumCongr (Equiv.mulLeft₀ μ hμ) (prodCongr ψ (Equiv.mulLeft₀ μ hμ)))

/-- **Proposition `prop:perm19` (b), "if" part**: `α` preserves incidence. -/
theorem alpha_inc (h : ∀ x : ZMod p, x ≠ 0 → π (μ * x) * ψ = φ * π x)
    (x : Pt p α) (l : Ln p α) :
    inc π (alphaP hμ φ x) (alphaL hμ ψ l) ↔ inc π x l := by
  rcases x with _ | c | ⟨c, k⟩ <;> rcases l with _ | d | ⟨j, t⟩ <;>
    simp only [alphaP, alphaL, optionCongr_apply, Option.map_some, Option.map_none,
      sumCongr_apply, Sum.map_inl, Sum.map_inr, prodCongr_apply, Prod.map, mulLeft₀_apply',
      inc, mul_right_inj' hμ]
  · constructor
    · rintro ⟨hct, hk⟩
      have hct' : c ≠ t := fun e => hct (e ▸ rfl)
      refine ⟨hct', ?_⟩
      have := congrArg (fun g : Perm α => g j) (h (c - t) (sub_ne_zero.mpr hct'))
      simp only [Perm.mul_apply] at this
      rw [mul_sub, hk] at this
      exact φ.injective this.symm
    · rintro ⟨hct, hk⟩
      refine ⟨fun e => hct (mul_right_injective₀ hμ e), ?_⟩
      have := congrArg (fun g : Perm α => g j) (h (c - t) (sub_ne_zero.mpr hct))
      simp only [Perm.mul_apply] at this
      rw [← mul_sub, this, hk]

/-- **Proposition `prop:perm19` (b), "if" part**: `α σ = σ^μ α`. -/
theorem alpha_comm (x : Pt p α) (l : Ln p α) :
    alphaP hμ φ (sigP 1 x) = sigP μ (alphaP hμ φ x) ∧
      alphaL hμ ψ (sigL 1 l) = sigL μ (alphaL hμ ψ l) := by
  constructor
  · rcases x with _ | c | ⟨c, k⟩ <;> simp [alphaP, mul_add]
  · rcases l with _ | d | ⟨j, t⟩ <;> simp [alphaL, mul_add]

end If

section OnlyIf

variable (π : ZMod p → Perm α)

theorem sigP_fixed {μ : ZMod p} (hμ : μ ≠ 0) {x : Pt p α} (h : sigP μ x = x) : x = none := by
  rcases x with _ | c | ⟨c, k⟩
  · rfl
  · simp at h; exact absurd h hμ
  · simp at h; exact absurd h hμ

theorem sigL_fixed {μ : ZMod p} (hμ : μ ≠ 0) {l : Ln p α} (h : sigL μ l = l) : l = none := by
  rcases l with _ | c | ⟨j, t⟩
  · rfl
  · simp at h; exact absurd h hμ
  · simp at h; exact absurd h hμ

theorem aP_sig {μ : ZMod p} (aP : Perm (Pt p α)) (hP : ∀ x, aP (sigP 1 x) = sigP μ (aP x))
    (n : ℕ) (x : Pt p α) : aP (sigP (n : ZMod p) x) = sigP ((n : ZMod p) * μ) (aP x) := by
  induction n generalizing x with
  | zero =>
    have h0 : ∀ y : Pt p α, sigP 0 y = y := by
      intro y; rcases y with _ | c | ⟨c, k⟩ <;> simp
    simp [h0]
  | succ n ih =>
    have e1 : sigP ((n + 1 : ℕ) : ZMod p) x = sigP 1 (sigP (n : ZMod p) x) := by
      rcases x with _ | c | ⟨c, k⟩ <;> simp [add_assoc]
    rw [e1, hP, ih]
    rcases aP x with _ | c | ⟨c, k⟩ <;> simp [add_mul, add_assoc]

theorem aL_sig {μ : ZMod p} (aL : Perm (Ln p α)) (hL : ∀ l, aL (sigL 1 l) = sigL μ (aL l))
    (n : ℕ) (l : Ln p α) : aL (sigL (n : ZMod p) l) = sigL ((n : ZMod p) * μ) (aL l) := by
  induction n generalizing l with
  | zero =>
    have h0 : ∀ y : Ln p α, sigL 0 y = y := by
      intro y; rcases y with _ | c | ⟨j, t⟩ <;> simp
    simp [h0]
  | succ n ih =>
    have e1 : sigL ((n + 1 : ℕ) : ZMod p) l = sigL 1 (sigL (n : ZMod p) l) := by
      rcases l with _ | c | ⟨j, t⟩ <;> simp [add_assoc]
    rw [e1, hL, ih]
    rcases aL l with _ | c | ⟨j, t⟩ <;> simp [add_mul, add_assoc]

/-- **Proposition `prop:perm19` (b), "only if" part**: a collineation `α` of the model with
`α σ = σ^μ α` (`μ ≠ 0`) gives `φ, ψ ∈ Sym(α)` with `π_{μx} ψ = φ π_x` for all `x ≠ 0`. -/
theorem exists_phi_psi [NeZero p] [Finite α] {μ : ZMod p} (hμ : μ ≠ 0)
    (aP : Perm (Pt p α)) (aL : Perm (Ln p α))
    (hinc : ∀ x l, inc π (aP x) (aL l) ↔ inc π x l)
    (hP : ∀ x, aP (sigP 1 x) = sigP μ (aP x)) (hL : ∀ l, aL (sigL 1 l) = sigL μ (aL l)) :
    ∃ φ ψ : Perm α, ∀ x : ZMod p, x ≠ 0 → π (μ * x) * ψ = φ * π x := by
  -- `α` fixes `P` and `ℓ`
  have hP0 : aP none = none := sigP_fixed hμ (by rw [← hP]; rfl)
  have hL0 : aL none = none := sigL_fixed hμ (by rw [← hL]; rfl)
  -- `α ℓ_0 = ℓ_s`
  obtain ⟨s, hs⟩ : ∃ s, aP (some (.inl 0)) = some (.inl s) := by
    have h := (hinc (some (.inl 0)) none).mpr trivial
    rw [hL0] at h
    rcases hx : aP (some (.inl 0)) with _ | s | ⟨c, k⟩
    · rw [hx] at h; exact h.elim
    · exact ⟨s, rfl⟩
    · rw [hx] at h; exact h.elim
  -- `α m_0 = m_s`
  have hm0 : aL (some (.inl 0)) = some (.inl s) := by
    have h1 := (hinc none (some (.inl 0))).mpr trivial
    have h2 := (hinc (some (.inl 0)) (some (.inl 0))).mpr rfl
    rw [hP0] at h1; rw [hs] at h2
    rcases hl : aL (some (.inl 0)) with _ | d | ⟨j, t⟩
    · rw [hl] at h1; exact h1.elim
    · rw [hl] at h2; rw [show s = d from h2]
    · rw [hl] at h1; exact h1.elim
  -- `α (0, k) = (s, φ k)`
  have hpt : ∀ k : α, ∃ k', aP (some (.inr (0, k))) = some (.inr (s, k')) := by
    intro k
    have h1 := (hinc (some (.inr (0, k))) (some (.inl 0))).mpr rfl
    rw [hm0] at h1
    rcases hx : aP (some (.inr (0, k))) with _ | c | ⟨c, k'⟩
    · rw [← hP0] at hx; exact absurd (aP.injective hx) (by simp)
    · have h2 := (hinc (some (.inr (0, k))) none).mp (by rw [hx, hL0]; trivial)
      exact h2.elim
    · rw [hx] at h1; exact ⟨k', by rw [show c = s from h1]⟩
  -- `α L_{j,0} = L_{ψ j, s}`
  have hln : ∀ j : α, ∃ j', aL (some (.inr (j, 0))) = some (.inr (j', s)) := by
    intro j
    have h1 := (hinc (some (.inl 0)) (some (.inr (j, 0)))).mpr rfl
    rw [hs] at h1
    rcases hl : aL (some (.inr (j, 0))) with _ | d | ⟨j', t⟩
    · rw [← hL0] at hl; exact absurd (aL.injective hl) (by simp)
    · rw [hl] at h1
      have h1' : s = d := h1
      subst h1'
      rw [← hm0] at hl; exact absurd (aL.injective hl) (by simp)
    · rw [hl] at h1; exact ⟨j', by rw [show s = t from h1]⟩
  choose φ hφ using hpt
  choose ψ hψ using hln
  have φinj : Function.Injective φ := by
    intro k k' h
    have := aP.injective ((hφ k).trans (h ▸ (hφ k').symm))
    simpa using this
  have ψinj : Function.Injective ψ := by
    intro j j' h
    have := aL.injective ((hψ j).trans (h ▸ (hψ j').symm))
    simpa using this
  refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp φinj),
    Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp ψinj), ?_⟩
  intro x hx
  ext j
  simp only [Perm.mul_apply, Equiv.ofBijective_apply]
  -- `(x, π_x j) ∈ L_{j,0}`
  have hI : inc π (some (.inr (x, π x j))) (some (.inr (j, 0))) := ⟨hx, by simp⟩
  have hx' := aP_sig aP hP x.val (some (.inr (0, π x j)))
  simp only [sigP_inr, zero_add, ZMod.natCast_zmod_val] at hx'
  rw [← hinc, hx', hφ, hψ] at hI
  simp only [sigP_inr] at hI
  obtain ⟨-, h2⟩ := (hI : s + x * μ ≠ s ∧ π (s + x * μ - s) (ψ j) = φ (π x j))
  rw [add_sub_cancel_left, mul_comm] at h2
  exact h2

end OnlyIf

end Plane18.Order19
