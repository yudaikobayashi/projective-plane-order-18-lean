import Plane18.Coords

/-!
# Incidence tables in coordinates and the incidence identities (I)-(VI)
-/

open Finset Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L]

namespace Coords

variable {pl : ProjectivePlane P L 18} {σ : Collineation pl} {T : Tri pl σ} (C : Coords T)

lemma ptG_mem (i : Fin 17) (X : ZMod 17) : C.ptG i X ∈ T.genPts := by
  unfold ptG
  exact zact_mem σ.toP 17 (fun z hz => T.genPts_inv hz) (C.Q_gen i) X

lemma ptS_mem (k : Fin 3) (z : ZMod 17) : C.ptS k z ∈ T.sidePts k := by
  unfold ptS
  exact zact_mem σ.toP 17 (fun z hz => T.sidePts_inv hz) (C.sP_mem k) z

lemma lnH_mem (j : Fin 17) (y : ZMod 17) : C.lnH j y ∈ T.genLines := by
  unfold lnH
  exact zact_mem σ.toL 17 (fun z hz => T.genLines_inv hz) (C.Λ_gen j) y

lemma lnV_mem (k : Fin 3) (w : ZMod 17) : C.lnV k w ∈ T.vLines k := by
  unfold lnV
  exact zact_mem σ.toL 17 (fun z hz => T.vLines_inv hz) (C.vL_mem k) w

lemma ptG_inj {i i' : Fin 17} {X X' : ZMod 17} (h : C.ptG i X = C.ptG i' X') :
    i = i' ∧ X = X' := by
  obtain ⟨ik, _, huniq⟩ := C.Q_cover _ (C.ptG_mem i X)
  have h1 := huniq (i, X) rfl
  have h2 := huniq (i', X') h
  have := h1.trans h2.symm
  simpa [Prod.ext_iff] using this

lemma lnH_inj {j j' : Fin 17} {y y' : ZMod 17} (h : C.lnH j y = C.lnH j' y') :
    j = j' ∧ y = y' := by
  obtain ⟨jk, _, huniq⟩ := C.Λ_cover _ (C.lnH_mem j y)
  have h1 := huniq (j, y) rfl
  have h2 := huniq (j', y') h
  have := h1.trans h2.symm
  simpa [Prod.ext_iff] using this

lemma ptS_inj {k : Fin 3} {z z' : ZMod 17} (h : C.ptS k z = C.ptS k z') : z = z' :=
  zact_inj σ.toP C.hσP (T.sidePts_moved (C.sP_mem k)) h

lemma lnV_inj {k : Fin 3} {w w' : ZMod 17} (h : C.lnV k w = C.lnV k w') : w = w' :=
  zact_inj σ.toL C.hσL (T.vLines_moved (C.vL_mem k)) h

lemma not_inc_ptG_side (i : Fin 17) (X : ZMod 17) (k : Fin 3) : ¬ pl.inc (C.ptG i X) (T.side k) := by
  have := C.ptG_mem i X
  simp only [Tri.genPts, Finset.mem_filter, mem_univ, true_and] at this
  exact this k

lemma inc_ptS_side (k : Fin 3) (z : ZMod 17) (k' : Fin 3) :
    pl.inc (C.ptS k z) (T.side k') ↔ k = k' := by
  have hmem := C.ptS_mem k z
  simp only [Tri.sidePts, Finset.mem_filter, mem_univ, true_and] at hmem
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, ha⟩ := T.side_inter hne hmem.1 h
    exact hmem.2 a ha
  · rintro rfl; exact hmem.1

lemma not_inc_vtx_lnH (a : Fin 3) (j : Fin 17) (y : ZMod 17) : ¬ pl.inc (T.vtx a) (C.lnH j y) := by
  have := C.lnH_mem j y
  simp only [Tri.genLines, Finset.mem_filter, mem_univ, true_and] at this
  exact this.2 a

lemma inc_vtx_lnV (a k : Fin 3) (w : ZMod 17) : pl.inc (T.vtx a) (C.lnV k w) ↔ a = k := by
  have hmem := C.lnV_mem k w
  simp only [Tri.vLines, Finset.mem_filter, mem_univ, true_and] at hmem
  constructor
  · intro h
    by_contra hne
    have hex : ∃ i : Fin 3, i ≠ k ∧ i ≠ a := by
      fin_cases k <;> fin_cases a <;> simp_all <;> decide
    obtain ⟨i, hik, hia⟩ := hex
    have hneq : T.vtx k ≠ T.vtx a := fun h' => hne (T.vtx_inj h').symm
    exact hmem.2 i (line_eq_of_two_points pl hneq hmem.1 h
      ((T.inc_iff k i).mpr (Ne.symm hik)) ((T.inc_iff a i).mpr (Ne.symm hia)))
  · rintro rfl; exact hmem.1

lemma inc_sP_zact_vL (k : Fin 3) (t : ZMod 17) :
    pl.inc (C.sP k) (zact σ.toL t (C.vL k)) ↔ t = 0 := by
  constructor
  · intro h
    have hm : zact σ.toL t (C.vL k) ∈ T.vLines k :=
      zact_mem σ.toL 17 (fun m hm => T.vLines_inv hm) (C.vL_mem k) t
    have hvL := C.vL_mem k
    simp only [Tri.vLines, Finset.mem_filter, mem_univ, true_and] at hm hvL
    by_contra ht
    have hne : zact σ.toL t (C.vL k) ≠ C.vL k := by
      intro heq
      apply ht
      apply zact_inj σ.toL C.hσL (T.vLines_moved (C.vL_mem k))
      rw [heq, zact_zero]; rfl
    have := point_eq_of_two_lines pl hne hm.1 hvL.1 h (C.sP_inc k)
    have hs := C.sP_mem k
    simp only [Tri.sidePts, Finset.mem_filter, mem_univ, true_and] at hs
    exact hs.2 k this.symm
  · rintro rfl
    rw [zact_zero]
    exact C.sP_inc k

/-- (I4) -/
lemma inc_ptS_lnV (k : Fin 3) (z w : ZMod 17) : pl.inc (C.ptS k z) (C.lnV k w) ↔ z = w := by
  rw [ptS, lnV, inc_zact_zact C.hσL, C.inc_sP_zact_vL]
  constructor
  · intro h; linear_combination -h
  · intro h; rw [h]; ring

lemma not_inc_ptS_lnV (k k' : Fin 3) (hkk : k ≠ k') (z w : ZMod 17) :
    ¬ pl.inc (C.ptS k z) (C.lnV k' w) := by
  intro h
  have hmem := C.ptS_mem k z
  simp only [Tri.sidePts, Finset.mem_filter, mem_univ, true_and] at hmem
  have hvk' := C.lnV_mem k' w
  simp only [Tri.vLines, Finset.mem_filter, mem_univ, true_and] at hvk'
  -- `vtx k'` is not on `side k'`, so the line `lnV k' w` and `side k` meet only in `vtx k'`
  have h1 : pl.inc (T.vtx k') (T.side k) := (T.inc_iff k' k).mpr (Ne.symm hkk)
  have hne : C.lnV k' w ≠ T.side k := hvk'.2 k
  have := point_eq_of_two_lines pl hne h hmem.1 hvk'.1 h1
  exact hmem.2 k' this

end Coords

end Plane18
