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

/-- Every line is a side, a line of some `V_k`, or general. -/
lemma line_trichotomy (m : L) :
    (∃ k, m = T.side k) ∨ (∃ k, m ∈ T.vLines k) ∨ m ∈ T.genLines := by
  by_cases hs : ∃ k, m = T.side k
  · exact Or.inl hs
  push Not at hs
  by_cases hv : ∃ a, pl.inc (T.vtx a) m
  · obtain ⟨a, ha⟩ := hv
    refine Or.inr (Or.inl ⟨a, ?_⟩)
    simp only [Tri.vLines, Finset.mem_filter, mem_univ, true_and]
    exact ⟨ha, hs⟩
  · push Not at hv
    refine Or.inr (Or.inr ?_)
    simp only [Tri.genLines, Finset.mem_filter, mem_univ, true_and]
    exact ⟨hs, hv⟩

/-- A line through a general point is not a side. -/
lemma ne_side_of_inc_ptG {m : L} {i : Fin 17} {X : ZMod 17} (h : pl.inc (C.ptG i X) m) (k : Fin 3) :
    m ≠ T.side k := fun hm => C.not_inc_ptG_side i X k (hm ▸ h)

/-- A general line and a line of some `V_k` are different. -/
lemma lnH_ne_lnV (j : Fin 17) (y : ZMod 17) (k : Fin 3) (w : ZMod 17) : C.lnH j y ≠ C.lnV k w :=
  fun h => C.not_inc_vtx_lnH k j y (h ▸ (C.inc_vtx_lnV k k w).mpr rfl)

lemma ptG_ne_ptS (i : Fin 17) (X : ZMod 17) (k : Fin 3) (z : ZMod 17) : C.ptG i X ≠ C.ptS k z := by
  intro h
  have := C.not_inc_ptG_side i X k
  apply this
  rw [h]
  exact (C.inc_ptS_side k z k).mpr rfl

lemma ptS_ne_ptS {k k' : Fin 3} (hkk : k ≠ k') (z z' : ZMod 17) : C.ptS k z ≠ C.ptS k' z' := by
  intro h
  have := (C.inc_ptS_side k z k).mpr rfl
  rw [h] at this
  exact hkk ((C.inc_ptS_side k' z' k).mp this).symm

/-- A line through two side points of different sides is general. -/
lemma genLine_of_two_sides {k k' : Fin 3} (hkk : k ≠ k') {z z' : ZMod 17} {m : L}
    (h : pl.inc (C.ptS k z) m) (h' : pl.inc (C.ptS k' z') m) : m ∈ T.genLines := by
  rcases line_trichotomy (T := T) m with ⟨c, hc⟩ | ⟨c, hc⟩ | hc
  · exfalso
    subst hc
    exact hkk (((C.inc_ptS_side k z c).mp h).trans ((C.inc_ptS_side k' z' c).mp h').symm)
  · exfalso
    obtain ⟨w, hw, _⟩ := C.vL_cover c m hc
    have hm : m = C.lnV c w := hw
    by_cases hck : k = c
    · by_cases hck' : k' = c
      · exact hkk (hck.trans hck'.symm)
      · rw [hm] at h'; exact C.not_inc_ptS_lnV k' c hck' z' w h'
    · rw [hm] at h; exact C.not_inc_ptS_lnV k c hck z w h
  · exact hc

/-- (I): for `d ≠ 0` exactly one `(j, t)` has `t, t - d ∈ f_ij`. -/
theorem ident_I (i : Fin 17) (d : ZMod 17) (hd : d ≠ 0) :
    ∃! jt : Fin 17 × ZMod 17, jt.2 ∈ C.f i jt.1 ∧ jt.2 - d ∈ C.f i jt.1 := by
  have hAB : C.ptG i 0 ≠ C.ptG i d := fun h => hd (C.ptG_inj h).2.symm
  obtain ⟨lam, ⟨hA, hB⟩, hlam⟩ := pl.line_through _ _ hAB
  have hgen : lam ∈ T.genLines := by
    rcases line_trichotomy (T := T) lam with ⟨k, hk⟩ | ⟨k, hk⟩ | hg
    · exact absurd hk (C.ne_side_of_inc_ptG hA k)
    · exfalso
      obtain ⟨w, hw, _⟩ := C.vL_cover k lam hk
      have hl : lam = C.lnV k w := hw
      rw [hl] at hA hB
      have h1 := (C.inc_ptG_lnV i 0 k w).mp hA
      have h2 := (C.inc_ptG_lnV i d k w).mp hB
      apply hd
      linear_combination h1 - h2
    · exact hg
  obtain ⟨⟨j, y⟩, hjy, _⟩ := C.Λ_cover lam hgen
  have hl : lam = C.lnH j y := hjy
  rw [hl] at hA hB hlam
  refine ⟨(j, y), ⟨?_, ?_⟩, ?_⟩
  · have := (C.inc_ptG_lnH i 0 j y).mp hA
    simpa using this
  · exact (C.inc_ptG_lnH i d j y).mp hB
  · rintro ⟨j', t'⟩ ⟨h1, h2⟩
    have hA' : pl.inc (C.ptG i 0) (C.lnH j' t') := (C.inc_ptG_lnH i 0 j' t').mpr (by simpa using h1)
    have hB' : pl.inc (C.ptG i d) (C.lnH j' t') := (C.inc_ptG_lnH i d j' t').mpr h2
    have := C.lnH_inj (hlam _ ⟨hA', hB'⟩)
    exact Prod.ext this.1 this.2

/-- (II), existence and uniqueness. -/
theorem ident_II (i : Fin 17) (k : Fin 3) (z : ZMod 17) (hz : z ≠ C.u k i) :
    ∃! jt : Fin 17 × ZMod 17, jt.2 ∈ C.f i jt.1 ∧ z = jt.2 - C.s k jt.1 := by
  have hAB : C.ptG i 0 ≠ C.ptS k z := C.ptG_ne_ptS i 0 k z
  obtain ⟨lam, ⟨hA, hB⟩, hlam⟩ := pl.line_through _ _ hAB
  have hgen : lam ∈ T.genLines := by
    rcases line_trichotomy (T := T) lam with ⟨c, hc⟩ | ⟨c, hc⟩ | hg
    · exact absurd hc (C.ne_side_of_inc_ptG hA c)
    · exfalso
      obtain ⟨w, hw, _⟩ := C.vL_cover c lam hc
      have hl : lam = C.lnV c w := hw
      by_cases hck : k = c
      · subst hck
        rw [hl] at hA hB
        have h1 := (C.inc_ptG_lnV i 0 k w).mp hA
        have h2 := (C.inc_ptS_lnV k z w).mp hB
        apply hz
        rw [h2]
        linear_combination h1
      · rw [hl] at hB
        exact C.not_inc_ptS_lnV k c hck z w hB
    · exact hg
  obtain ⟨⟨j, y⟩, hjy, _⟩ := C.Λ_cover lam hgen
  have hl : lam = C.lnH j y := hjy
  rw [hl] at hA hB hlam
  refine ⟨(j, y), ⟨?_, ?_⟩, ?_⟩
  · have := (C.inc_ptG_lnH i 0 j y).mp hA
    simpa using this
  · have := (C.inc_ptS_lnH k z j y).mp hB
    linear_combination -this
  · rintro ⟨j', t'⟩ ⟨h1, h2⟩
    have hA' : pl.inc (C.ptG i 0) (C.lnH j' t') := (C.inc_ptG_lnH i 0 j' t').mpr (by simpa using h1)
    have hB' : pl.inc (C.ptS k z) (C.lnH j' t') := (C.inc_ptS_lnH k z j' t').mpr (by
      linear_combination -h2)
    have := C.lnH_inj (hlam _ ⟨hA', hB'⟩)
    exact Prod.ext this.1 this.2

/-- (II), exclusion of `u^k_i`. -/
theorem ident_II_ne (i : Fin 17) (k : Fin 3) (j : Fin 17) (t : ZMod 17) (ht : t ∈ C.f i j) :
    t - C.s k j ≠ C.u k i := by
  intro h
  set z := C.u k i with hzdef
  have hAB : C.ptG i 0 ≠ C.ptS k z := C.ptG_ne_ptS i 0 k z
  have hAH : pl.inc (C.ptG i 0) (C.lnH j t) := (C.inc_ptG_lnH i 0 j t).mpr (by simpa using ht)
  have hBH : pl.inc (C.ptS k z) (C.lnH j t) := (C.inc_ptS_lnH k z j t).mpr (by
    linear_combination h)
  have hAV : pl.inc (C.ptG i 0) (C.lnV k z) := (C.inc_ptG_lnV i 0 k z).mpr (by simp [hzdef])
  have hBV : pl.inc (C.ptS k z) (C.lnV k z) := (C.inc_ptS_lnV k z z).mpr rfl
  obtain ⟨lam, _, hlam⟩ := pl.line_through _ _ hAB
  have h1 := hlam _ ⟨hAH, hBH⟩
  have h2 := hlam _ ⟨hAV, hBV⟩
  exact C.lnH_ne_lnV j t k z (h1.trans h2.symm)

/-- Every point is a vertex, a side point, or general. -/
lemma point_trichotomy (z : P) :
    (∃ a, z = T.vtx a) ∨ (∃ k, z ∈ T.sidePts k) ∨ z ∈ T.genPts := by
  by_cases hv : ∃ a, z = T.vtx a
  · exact Or.inl hv
  push Not at hv
  by_cases hs : ∃ k, pl.inc z (T.side k)
  · obtain ⟨k, hk⟩ := hs
    refine Or.inr (Or.inl ⟨k, ?_⟩)
    simp only [Tri.sidePts, Finset.mem_filter, mem_univ, true_and]
    exact ⟨hk, hv⟩
  · push Not at hs
    refine Or.inr (Or.inr ?_)
    simp only [Tri.genPts, Finset.mem_filter, mem_univ, true_and]
    exact hs

lemma exists_ptG {z : P} (hz : z ∈ T.genPts) : ∃ i X, z = C.ptG i X := by
  obtain ⟨⟨i, X⟩, h, _⟩ := C.Q_cover z hz
  exact ⟨i, X, h⟩

lemma exists_ptS {k : Fin 3} {z : P} (hz : z ∈ T.sidePts k) : ∃ x, z = C.ptS k x := by
  obtain ⟨x, h, _⟩ := C.sP_cover k z hz
  exact ⟨x, h⟩

lemma exists_lnH {m : L} (hm : m ∈ T.genLines) : ∃ j y, m = C.lnH j y := by
  obtain ⟨⟨j, y⟩, h, _⟩ := C.Λ_cover m hm
  exact ⟨j, y, h⟩

/-- (III), existence and uniqueness. -/
theorem ident_III (j : Fin 17) (k : Fin 3) (w : ZMod 17) (hw : w ≠ -C.s k j) :
    ∃! it : Fin 17 × ZMod 17, it.2 ∈ C.f it.1 j ∧ w = C.u k it.1 - it.2 := by
  have hne : C.lnH j 0 ≠ C.lnV k w := C.lnH_ne_lnV j 0 k w
  obtain ⟨Z, ⟨hZA, hZB⟩, hZ⟩ := pl.point_on _ _ hne
  have hgen : Z ∈ T.genPts := by
    rcases point_trichotomy (T := T) Z with ⟨a, ha⟩ | ⟨c, hc⟩ | hg
    · exact absurd (ha ▸ hZA) (C.not_inc_vtx_lnH a j 0)
    · exfalso
      obtain ⟨x, hx⟩ := C.exists_ptS hc
      rw [hx] at hZA hZB
      by_cases hck : c = k
      · subst hck
        have h1 := (C.inc_ptS_lnV c x w).mp hZB
        have h2 := (C.inc_ptS_lnH c x j 0).mp hZA
        apply hw
        rw [← h1]
        linear_combination -h2
      · exact C.not_inc_ptS_lnV c k hck x w hZB
    · exact hg
  obtain ⟨i, X, hX⟩ := C.exists_ptG hgen
  rw [hX] at hZA hZB hZ
  refine ⟨(i, -X), ⟨?_, ?_⟩, ?_⟩
  · have := (C.inc_ptG_lnH i X j 0).mp hZA
    simpa using this
  · have := (C.inc_ptG_lnV i X k w).mp hZB
    linear_combination this
  · rintro ⟨i', t'⟩ ⟨h1, h2⟩
    have hA' : pl.inc (C.ptG i' (-t')) (C.lnH j 0) := (C.inc_ptG_lnH i' (-t') j 0).mpr (by
      simpa using h1)
    have hB' : pl.inc (C.ptG i' (-t')) (C.lnV k w) := (C.inc_ptG_lnV i' (-t') k w).mpr (by
      linear_combination h2)
    have := C.ptG_inj (hZ _ ⟨hA', hB'⟩)
    have e1 : i' = i := this.1
    have e2 : -t' = X := this.2
    exact Prod.ext e1 (by linear_combination -e2)

/-- (III), exclusion of `-s^k_j`. -/
theorem ident_III_ne (j : Fin 17) (k : Fin 3) (i : Fin 17) (t : ZMod 17) (ht : t ∈ C.f i j) :
    C.u k i - t ≠ -C.s k j := by
  intro h
  set w := C.u k i - t with hw
  have hne : C.lnH j 0 ≠ C.lnV k w := C.lnH_ne_lnV j 0 k w
  have hG : pl.inc (C.ptG i (-t)) (C.lnH j 0) := (C.inc_ptG_lnH i (-t) j 0).mpr (by simpa using ht)
  have hGV : pl.inc (C.ptG i (-t)) (C.lnV k w) := (C.inc_ptG_lnV i (-t) k w).mpr (by
    rw [hw]; ring)
  have hS : pl.inc (C.ptS k w) (C.lnH j 0) := (C.inc_ptS_lnH k w j 0).mpr (by
    linear_combination -h)
  have hSV : pl.inc (C.ptS k w) (C.lnV k w) := (C.inc_ptS_lnV k w w).mpr rfl
  obtain ⟨Z, _, hZ⟩ := pl.point_on _ _ hne
  have h1 := hZ _ ⟨hG, hGV⟩
  have h2 := hZ _ ⟨hS, hSV⟩
  exact C.ptG_ne_ptS i (-t) k w (h1.trans h2.symm)

end Coords

end Plane18
