import Plane18.Identities

/-!
# Gauge: re-choosing the orbit representatives (Proposition "Normal form")

Replacing `Q_i ↦ σ^{r_i} Q_i`, `Λ_j ↦ σ^{c_j} Λ_j`, `v_k ↦ σ^{τ_k} v_k` changes the data to
`f'_{ij} = f_{ij} + r_i - c_j`, `s'^k_j = s^k_j - c_j + τ_k`, `u'^k_i = u^k_i + r_i - τ_k`.
-/

open Finset Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L]

namespace Coords

variable {pl : ProjectivePlane P L 18} {σ : Collineation pl} {T : Tri pl σ} (C : Coords T)

/-- Composition of powers. -/
lemma zact_zact_P (hσP : σ.toP ^ 17 = 1) (a b : ZMod 17) (z : P) : zact σ.toP a (zact σ.toP b z) = zact σ.toP (a + b) z := by
  rw [← Equiv.Perm.mul_apply, ← zact_add σ.toP hσP]

lemma zact_zact_L (hσL : σ.toL ^ 17 = 1) (a b : ZMod 17) (m : L) : zact σ.toL a (zact σ.toL b m) = zact σ.toL (a + b) m := by
  rw [← Equiv.Perm.mul_apply, ← zact_add σ.toL hσL]

/-- Re-choosing the representatives. -/
noncomputable def reindex (r c : Fin 17 → ZMod 17) (τ : Fin 3 → ZMod 17) : Coords T where
  hσP := C.hσP
  hσL := C.hσL
  Q := fun i => zact σ.toP (r i) (C.Q i)
  Λ := fun j => zact σ.toL (c j) (C.Λ j)
  sP := fun k => zact σ.toP (τ k) (C.sP k)
  vL := fun k => zact σ.toL (τ k) (C.vL k)
  Q_gen := fun i => zact_mem σ.toP 17 (fun z hz => T.genPts_inv hz) (C.Q_gen i) (r i)
  Q_cover := by
    intro z hz
    obtain ⟨⟨i0, X0⟩, h0, huniq⟩ := C.Q_cover z hz
    refine ⟨(i0, X0 - r i0), ?_, ?_⟩
    · show z = zact σ.toP (X0 - r i0) (zact σ.toP (r i0) (C.Q i0))
      rw [zact_zact_P C.hσP]; simpa using h0
    · rintro ⟨i, X⟩ h
      have h' : z = zact σ.toP (X + r i) (C.Q i) := by
        have : z = zact σ.toP X (zact σ.toP (r i) (C.Q i)) := h
        rw [this, zact_zact_P C.hσP]
      have := huniq (i, X + r i) h'
      have e1 : i = i0 := (Prod.ext_iff.mp this).1
      have e2 : X + r i = X0 := (Prod.ext_iff.mp this).2
      subst e1
      exact Prod.ext rfl (by simp only; linear_combination e2)
  Λ_gen := fun j => zact_mem σ.toL 17 (fun z hz => T.genLines_inv hz) (C.Λ_gen j) (c j)
  Λ_cover := by
    intro m hm
    obtain ⟨⟨j0, y0⟩, h0, huniq⟩ := C.Λ_cover m hm
    refine ⟨(j0, y0 - c j0), ?_, ?_⟩
    · show m = zact σ.toL (y0 - c j0) (zact σ.toL (c j0) (C.Λ j0))
      rw [zact_zact_L C.hσL]; simpa using h0
    · rintro ⟨j, y⟩ h
      have h' : m = zact σ.toL (y + c j) (C.Λ j) := by
        have : m = zact σ.toL y (zact σ.toL (c j) (C.Λ j)) := h
        rw [this, zact_zact_L C.hσL]
      have := huniq (j, y + c j) h'
      have e1 : j = j0 := (Prod.ext_iff.mp this).1
      have e2 : y + c j = y0 := (Prod.ext_iff.mp this).2
      subst e1
      exact Prod.ext rfl (by simp only; linear_combination e2)
  sP_mem := fun k => zact_mem σ.toP 17 (fun z hz => T.sidePts_inv hz) (C.sP_mem k) (τ k)
  sP_inc := fun k => (inc_zact σ (τ k) (C.sP k) (C.vL k)).mpr (C.sP_inc k)
  sP_cover := by
    intro k z hz
    obtain ⟨m0, h0, huniq⟩ := C.sP_cover k z hz
    refine ⟨m0 - τ k, ?_, ?_⟩
    · show z = zact σ.toP (m0 - τ k) (zact σ.toP (τ k) (C.sP k))
      rw [zact_zact_P C.hσP]; simpa using h0
    · intro m h
      have h' : z = zact σ.toP (m + τ k) (C.sP k) := by
        have : z = zact σ.toP m (zact σ.toP (τ k) (C.sP k)) := h
        rw [this, zact_zact_P C.hσP]
      have := huniq (m + τ k) h'
      linear_combination this
  vL_mem := fun k => zact_mem σ.toL 17 (fun z hz => T.vLines_inv hz) (C.vL_mem k) (τ k)
  vL_cover := by
    intro k m hm
    obtain ⟨w0, h0, huniq⟩ := C.vL_cover k m hm
    refine ⟨w0 - τ k, ?_, ?_⟩
    · show m = zact σ.toL (w0 - τ k) (zact σ.toL (τ k) (C.vL k))
      rw [zact_zact_L C.hσL]; simpa using h0
    · intro w h
      have h' : m = zact σ.toL (w + τ k) (C.vL k) := by
        have : m = zact σ.toL w (zact σ.toL (τ k) (C.vL k)) := h
        rw [this, zact_zact_L C.hσL]
      have := huniq (w + τ k) h'
      linear_combination this

/-- `inc (σ^a z) (σ^b (σ^c ℓ)) ↔ inc z (σ^(b + c - a) ℓ)`. -/
lemma inc_zact_zact_zact (hσL : σ.toL ^ 17 = 1) (a b c : ZMod 17) (z : P) (ℓ : L) :
    pl.inc (zact σ.toP a z) (zact σ.toL b (zact σ.toL c ℓ)) ↔
      pl.inc z (zact σ.toL (b + c - a) ℓ) := by
  rw [zact_zact_L hσL, inc_zact_zact hσL]

lemma reindex_s (r c : Fin 17 → ZMod 17) (τ : Fin 3 → ZMod 17) (k : Fin 3) (j : Fin 17) :
    (C.reindex r c τ).s k j = C.s k j - c j + τ k := by
  have h := (C.reindex r c τ).inc_s k j
  change pl.inc (zact σ.toP (τ k) (C.sP k))
    (zact σ.toL ((C.reindex r c τ).s k j) (zact σ.toL (c j) (C.Λ j))) at h
  rw [inc_zact_zact_zact C.hσL] at h
  have := C.s_unique h
  linear_combination this

lemma reindex_u (r c : Fin 17 → ZMod 17) (τ : Fin 3 → ZMod 17) (k : Fin 3) (i : Fin 17) :
    (C.reindex r c τ).u k i = C.u k i + r i - τ k := by
  have h := (C.reindex r c τ).inc_u k i
  change pl.inc (zact σ.toP (r i) (C.Q i))
    (zact σ.toL ((C.reindex r c τ).u k i) (zact σ.toL (τ k) (C.vL k))) at h
  rw [inc_zact_zact_zact C.hσL] at h
  have := C.u_unique h
  linear_combination this

lemma reindex_f (r c : Fin 17 → ZMod 17) (τ : Fin 3 → ZMod 17) (i j : Fin 17) (t : ZMod 17) :
    t ∈ (C.reindex r c τ).f i j ↔ t + c j - r i ∈ C.f i j := by
  rw [mem_f, mem_f]
  change pl.inc (zact σ.toP (r i) (C.Q i)) (zact σ.toL t (zact σ.toL (c j) (C.Λ j))) ↔ _
  rw [inc_zact_zact_zact C.hσL]

/-- Normal form: `s^0_j = 0`, `u^0_i = 0`, and `s^1_0 = s^2_0 = 0`. -/
theorem exists_normal_coords (hσP : σ.toP ^ 17 = 1) (hσL : σ.toL ^ 17 = 1) :
    ∃ C : Coords T, (∀ j, C.s 0 j = 0) ∧ (∀ i, C.u 0 i = 0) ∧ C.s 1 0 = 0 ∧ C.s 2 0 = 0 := by
  obtain ⟨C0⟩ := nonempty_coords T hσP hσL
  let j0 : Fin 17 := 0
  let τ : Fin 3 → ZMod 17 := fun k => C0.s 0 j0 - C0.s k j0
  refine ⟨C0.reindex (fun i => -C0.u 0 i) (fun j => C0.s 0 j) τ, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [C0.reindex_s]
    simp only [τ]
    ring
  · intro i
    rw [C0.reindex_u]
    simp only [τ]
    ring
  · rw [C0.reindex_s]
    simp only [τ]
    ring
  · rw [C0.reindex_s]
    simp only [τ]
    ring

end Coords

end Plane18
