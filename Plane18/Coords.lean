import Plane18.OrbitStructure

/-!
# Coordinates for the triangle case

Representatives `Q_i`, `Λ_j`, `s_k`, `v_k` of the orbits and the coordinate functions
`f_ij`, `s^k_j`, `u^k_i` of the paper (Section "Coordinates and incidence identities").
-/

open Finset Equiv
open scoped Classical

namespace Plane18

section inj

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) {p : ℕ} [hp : Fact p.Prime]

lemma zact_inj (hg : g ^ p = 1) {s : α} (hs : g s ≠ s) {m m' : ZMod p}
    (h : zact g m s = zact g m' s) : m = m' := by
  have h2 : zact g (-m' + m) s = s := by
    rw [zact_add g hg, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← zact_add g hg,
      neg_add_cancel, zact_zero]; rfl
  have := zact_free g p hg hs h2
  linear_combination this

end inj

variable {P L : Type*} [Fintype P] [Fintype L]

/-- Choices of orbit representatives. -/
structure Coords {pl : ProjectivePlane P L 18} {σ : Collineation pl} (T : Tri pl σ) where
  hσP : σ.toP ^ 17 = 1
  hσL : σ.toL ^ 17 = 1
  Q : Fin 17 → P
  Λ : Fin 17 → L
  sP : Fin 3 → P
  vL : Fin 3 → L
  Q_gen : ∀ i, Q i ∈ T.genPts
  Q_cover : ∀ z ∈ T.genPts, ∃! ik : Fin 17 × ZMod 17, z = zact σ.toP ik.2 (Q ik.1)
  Λ_gen : ∀ j, Λ j ∈ T.genLines
  Λ_cover : ∀ m ∈ T.genLines, ∃! jk : Fin 17 × ZMod 17, m = zact σ.toL jk.2 (Λ jk.1)
  sP_mem : ∀ k, sP k ∈ T.sidePts k
  sP_inc : ∀ k, pl.inc (sP k) (vL k)
  sP_cover : ∀ k, ∀ z ∈ T.sidePts k, ∃! m : ZMod 17, z = zact σ.toP m (sP k)
  vL_mem : ∀ k, vL k ∈ T.vLines k
  vL_cover : ∀ k, ∀ m ∈ T.vLines k, ∃! w : ZMod 17, m = zact σ.toL w (vL k)

theorem nonempty_coords {pl : ProjectivePlane P L 18} {σ : Collineation pl} (T : Tri pl σ)
    (hσP : σ.toP ^ 17 = 1) (hσL : σ.toL ^ 17 = 1) : Nonempty (Coords T) := by
  obtain ⟨Q, hQ, hQc⟩ := T.genPts_reps hσP
  obtain ⟨Λ, hΛ, hΛc⟩ := T.genLines_reps hσL
  have hv : ∀ k, ∃ v, v ∈ T.vLines k := by
    intro k
    have : (T.vLines k).Nonempty := by
      rw [← Finset.card_pos, T.card_vLines]; norm_num
    exact this
  choose vL hvL using hv
  have hs : ∀ k, ∃ s, (s ∈ T.sidePts k ∧ pl.inc s (vL k)) := fun k =>
    (T.vLine_meets_side (hvL k)).exists
  choose sP hsP hsPv using hs
  exact ⟨⟨hσP, hσL, Q, Λ, sP, vL, hQ, hQc, hΛ, hΛc, hsP, hsPv,
    fun k => T.sidePts_cover hσP k (hsP k), hvL, fun k => T.vLines_cover hσL k (hvL k)⟩⟩

instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

namespace Coords

variable {pl : ProjectivePlane P L 18} {σ : Collineation pl} {T : Tri pl σ} (C : Coords T)

/-- `s_k ∈ σ^t Λ_j` for exactly one `t`. -/
lemma exists_s (k : Fin 3) (j : Fin 17) :
    ∃! t : ZMod 17, pl.inc (C.sP k) (zact σ.toL t (C.Λ j)) := by
  obtain ⟨z0, ⟨hz0S, hz0m⟩, hz0uniq⟩ := T.genLine_meets_side (C.Λ_gen j) k
  obtain ⟨m, hm, hmuniq⟩ := C.sP_cover k z0 hz0S
  refine ⟨-m, ?_, ?_⟩
  · have h1 : zact σ.toP (-m) z0 = C.sP k := by
      rw [hm, ← Equiv.Perm.mul_apply, ← zact_add σ.toP C.hσP, neg_add_cancel, zact_zero]; rfl
    rw [← h1]
    exact (inc_zact σ (-m) z0 (C.Λ j)).mpr hz0m
  · intro t ht
    have h2 : pl.inc (zact σ.toP (-t) (C.sP k)) (C.Λ j) := by
      have := (inc_zact σ (-t) (C.sP k) (zact σ.toL t (C.Λ j))).mpr ht
      rwa [← Equiv.Perm.mul_apply (zact σ.toL (-t)), ← zact_add σ.toL C.hσL, neg_add_cancel,
        zact_zero] at this
    have h3 : zact σ.toP (-t) (C.sP k) ∈ T.sidePts k :=
      zact_mem σ.toP 17 (fun z hz => T.sidePts_inv hz) (C.sP_mem k) (-t)
    have h4 := hz0uniq _ ⟨h3, h2⟩
    have := zact_inj σ.toP C.hσP (T.sidePts_moved (C.sP_mem k)) (h4.trans hm)
    linear_combination (-1 : ZMod 17) * this

/-- `Q_i ∈ σ^t v_k` for exactly one `t`. -/
lemma exists_u (k : Fin 3) (i : Fin 17) :
    ∃! t : ZMod 17, pl.inc (C.Q i) (zact σ.toL t (C.vL k)) := by
  obtain ⟨m0, ⟨hm0V, hQm0⟩, huniq⟩ := T.genPt_on_vLine (C.Q_gen i) k
  obtain ⟨w, hw, hwuniq⟩ := C.vL_cover k m0 hm0V
  refine ⟨w, show pl.inc (C.Q i) (zact σ.toL w (C.vL k)) by rw [← hw]; exact hQm0, ?_⟩
  intro t ht
  have h3 : zact σ.toL t (C.vL k) ∈ T.vLines k :=
    zact_mem σ.toL 17 (fun m hm => T.vLines_inv hm) (C.vL_mem k) t
  have h4 := huniq _ ⟨h3, ht⟩
  exact zact_inj σ.toL C.hσL (T.vLines_moved (C.vL_mem k)) (h4.trans hw)

/-- The coordinate `s^k_j`. -/
noncomputable def s (k : Fin 3) (j : Fin 17) : ZMod 17 := (C.exists_s k j).exists.choose

/-- The coordinate `u^k_i`. -/
noncomputable def u (k : Fin 3) (i : Fin 17) : ZMod 17 := (C.exists_u k i).exists.choose

/-- The block `f_ij = {t : Q_i ∈ σ^t Λ_j}`. -/
noncomputable def f (i j : Fin 17) : Finset (ZMod 17) :=
  univ.filter fun t => pl.inc (C.Q i) (zact σ.toL t (C.Λ j))

lemma inc_s (k : Fin 3) (j : Fin 17) : pl.inc (C.sP k) (zact σ.toL (C.s k j) (C.Λ j)) :=
  (C.exists_s k j).exists.choose_spec

lemma s_unique {k : Fin 3} {j : Fin 17} {t : ZMod 17}
    (h : pl.inc (C.sP k) (zact σ.toL t (C.Λ j))) : t = C.s k j :=
  (C.exists_s k j).unique h (C.inc_s k j)

lemma inc_u (k : Fin 3) (i : Fin 17) : pl.inc (C.Q i) (zact σ.toL (C.u k i) (C.vL k)) :=
  (C.exists_u k i).exists.choose_spec

lemma u_unique {k : Fin 3} {i : Fin 17} {t : ZMod 17}
    (h : pl.inc (C.Q i) (zact σ.toL t (C.vL k))) : t = C.u k i :=
  (C.exists_u k i).unique h (C.inc_u k i)

lemma mem_f {i j : Fin 17} {t : ZMod 17} :
    t ∈ C.f i j ↔ pl.inc (C.Q i) (zact σ.toL t (C.Λ j)) := by
  simp [f]

/-- The point `(i, X) = σ^X Q_i`. -/
noncomputable def ptG (i : Fin 17) (X : ZMod 17) : P := zact σ.toP X (C.Q i)
/-- The line `H_{j,y} = σ^y Λ_j`. -/
noncomputable def lnH (j : Fin 17) (y : ZMod 17) : L := zact σ.toL y (C.Λ j)
/-- The side point `(k, z) = σ^z s_k`. -/
noncomputable def ptS (k : Fin 3) (z : ZMod 17) : P := zact σ.toP z (C.sP k)
/-- The line `V_{k,w} = σ^w v_k`. -/
noncomputable def lnV (k : Fin 3) (w : ZMod 17) : L := zact σ.toL w (C.vL k)

lemma inc_zact_zact (hσL : σ.toL ^ 17 = 1) (a b : ZMod 17) (z : P) (ℓ : L) :
    pl.inc (zact σ.toP a z) (zact σ.toL b ℓ) ↔ pl.inc z (zact σ.toL (b - a) ℓ) := by
  have h : zact σ.toL b ℓ = zact σ.toL a (zact σ.toL (b - a) ℓ) := by
    rw [← Equiv.Perm.mul_apply, ← zact_add σ.toL hσL]
    congr 2
    ring
  rw [h]
  exact inc_zact σ a z _

/-- (I1) -/
lemma inc_ptG_lnH (i : Fin 17) (X : ZMod 17) (j : Fin 17) (y : ZMod 17) :
    pl.inc (C.ptG i X) (C.lnH j y) ↔ y - X ∈ C.f i j := by
  rw [mem_f]
  exact inc_zact_zact C.hσL X y (C.Q i) (C.Λ j)

/-- (I2) -/
lemma inc_ptS_lnH (k : Fin 3) (z : ZMod 17) (j : Fin 17) (y : ZMod 17) :
    pl.inc (C.ptS k z) (C.lnH j y) ↔ y - z = C.s k j := by
  constructor
  · intro h
    exact C.s_unique ((inc_zact_zact C.hσL z y (C.sP k) (C.Λ j)).mp h)
  · intro h
    rw [ptS, lnH, inc_zact_zact C.hσL]
    rw [h]
    exact C.inc_s k j

/-- (I3) -/
lemma inc_ptG_lnV (i : Fin 17) (X : ZMod 17) (k : Fin 3) (w : ZMod 17) :
    pl.inc (C.ptG i X) (C.lnV k w) ↔ w - X = C.u k i := by
  constructor
  · intro h
    exact C.u_unique ((inc_zact_zact C.hσL X w (C.Q i) (C.vL k)).mp h)
  · intro h
    rw [ptG, lnV, inc_zact_zact C.hσL]
    rw [h]
    exact C.inc_u k i

end Coords

end Plane18
