import Plane18.Gauge
import Plane18.Reduction

/-!
# From the incidence identities to rows and compatibility
-/

open Finset Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L]

namespace Coords

variable {pl : ProjectivePlane P L 18} {σ : Collineation pl} {T : Tri pl σ} (C : Coords T)

/-- Normalisation: `s^0_j = 0` and `u^0_i = 0`. -/
def Normal : Prop := (∀ j, C.s 0 j = 0) ∧ (∀ i, C.u 0 i = 0)

lemma bijective_diff {a b : Fin 3} (hab : a ≠ b) :
    Function.Bijective (fun j : Fin 17 => C.s a j - C.s b j) := by
  constructor
  · intro j j' h
    obtain ⟨j0, _, huniq⟩ := C.ident_IV hab (C.s a j - C.s b j)
    exact (huniq j rfl).trans (huniq j' h.symm).symm
  · intro d
    obtain ⟨j, hj, _⟩ := C.ident_IV hab d
    exact ⟨j, hj⟩

variable {C}

lemma zero_notMem_f (hn : C.Normal) (i j : Fin 17) : (0 : ZMod 17) ∉ C.f i j := by
  intro h
  have := C.ident_II_ne i 0 j 0 h
  apply this
  rw [hn.1 j, hn.2 i]; ring

lemma col_unique_exists (hn : C.Normal) (i : Fin 17) {x : ZMod 17} (hx : x ≠ 0) :
    ∃! j : Fin 17, x ∈ C.f i j := by
  have h := C.ident_II i 0 x (by rw [hn.2 i]; exact hx)
  obtain ⟨⟨j, t⟩, ⟨ht, hxt⟩, huniq⟩ := h
  have hxt' : x = t := by rw [hn.1 j] at hxt; simpa using hxt
  refine ⟨j, by rw [hxt']; exact ht, ?_⟩
  intro j' hj'
  have := huniq (j', x) ⟨hj', by rw [hn.1 j']; ring⟩
  exact (Prod.ext_iff.mp this).1

/-- The column of `x` in row `i`. -/
noncomputable def col (hn : C.Normal) (i : Fin 17) (x : ZMod 17) : Fin 17 :=
  if h : x ≠ 0 then (col_unique_exists hn i h).exists.choose else 0

lemma mem_f_col (hn : C.Normal) (i : Fin 17) {x : ZMod 17} (hx : x ≠ 0) : x ∈ C.f i (col hn i x) := by
  unfold col
  rw [dif_pos hx]
  exact (col_unique_exists hn i hx).exists.choose_spec

lemma col_eq (hn : C.Normal) (i : Fin 17) {x : ZMod 17} {j : Fin 17} (hx : x ∈ C.f i j) :
    col hn i x = j := by
  have hx0 : x ≠ 0 := fun h => zero_notMem_f hn i j (h ▸ hx)
  exact (col_unique_exists hn i hx0).unique (mem_f_col hn i hx0) hx

/-- The columns are indexed by `α = s^1_j`. -/
lemma bijective_s1 (hn : C.Normal) : Function.Bijective (fun j : Fin 17 => C.s 1 j) := by
  have h := bijective_diff C (a := 1) (b := 0) (by decide)
  simpa [hn.1] using h

noncomputable def colEquiv (hn : C.Normal) : Fin 17 ≃ ZMod 17 := Equiv.ofBijective _ (bijective_s1 hn)

/-- The orthomorphism `θ(s^1_j) = s^2_j`. -/
noncomputable def theta (hn : C.Normal) (α : ZMod 17) : ZMod 17 := C.s 2 ((colEquiv hn).symm α)

lemma colEquiv_apply (hn : C.Normal) (j : Fin 17) : colEquiv hn j = C.s 1 j := rfl

lemma theta_s1 (hn : C.Normal) (j : Fin 17) : theta hn (C.s 1 j) = C.s 2 j := by
  unfold theta
  rw [← colEquiv_apply hn j, Equiv.symm_apply_apply]

/-- `θ` is a normalised orthomorphism. -/
theorem orth0_theta (hn : C.Normal) (h10 : C.s 1 0 = 0) (h20 : C.s 2 0 = 0) :
    Orth0 (theta hn) := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : Function.Bijective (fun j : Fin 17 => C.s 2 j) := by
      have := bijective_diff C (a := 2) (b := 0) (by decide)
      simpa [hn.1] using this
    exact h2.comp (colEquiv hn).symm.bijective
  · have h3 := bijective_diff C (a := 2) (b := 1) (by decide)
    have : (fun α => theta hn α - α) = (fun j : Fin 17 => C.s 2 j - C.s 1 j) ∘ (colEquiv hn).symm := by
      funext α
      simp only [Function.comp, theta]
      have : C.s 1 ((colEquiv hn).symm α) = α := by
        rw [← colEquiv_apply hn, Equiv.apply_symm_apply]
      rw [this]
    rw [this]
    exact h3.comp (colEquiv hn).symm.bijective
  · have : (colEquiv hn).symm 0 = 0 := by
      rw [Equiv.symm_apply_eq]
      exact h10.symm
    unfold theta
    rw [this]; exact h20

/-- The row function `g_i(x) = α_j` for `x ∈ f_ij`, and `g_i(0) = 0`. -/
noncomputable def rowFun (hn : C.Normal) (i : Fin 17) (x : ZMod 17) : ZMod 17 :=
  if x = 0 then 0 else C.s 1 (col hn i x)

lemma rowFun_zero (hn : C.Normal) (i : Fin 17) : rowFun hn i 0 = 0 := by simp [rowFun]

lemma rowFun_of_mem (hn : C.Normal) {i j : Fin 17} {x : ZMod 17} (hx : x ∈ C.f i j) :
    rowFun hn i x = C.s 1 j := by
  have hx0 : x ≠ 0 := fun h => zero_notMem_f hn i j (h ▸ hx)
  unfold rowFun
  rw [if_neg hx0, col_eq hn i hx]

lemma rowFun_eq_iff (hn : C.Normal) {i : Fin 17} {x y : ZMod 17} (hx : x ≠ 0) (hy : y ≠ 0) :
    rowFun hn i x = rowFun hn i y ↔ col hn i x = col hn i y := by
  unfold rowFun
  rw [if_neg hx, if_neg hy]
  exact ⟨fun h => (bijective_s1 hn).1 h, fun h => by rw [h]⟩

theorem row_R1 (hn : C.Normal) (i : Fin 17) : R1 (rowFun hn i) := by
  intro d hd
  obtain ⟨⟨j, t⟩, ⟨ht1, ht2⟩, huniq⟩ := C.ident_I i d hd
  have ht0 : t ≠ 0 := fun h => zero_notMem_f hn i j (h ▸ ht1)
  have ht0' : t - d ≠ 0 := fun h => zero_notMem_f hn i j (h ▸ ht2)
  refine ⟨t, ⟨ht0, ht0', ?_⟩, ?_⟩
  · rw [rowFun_of_mem hn ht1, rowFun_of_mem hn ht2]
  · rintro x ⟨hx0, hxd0, hx⟩
    rw [rowFun_eq_iff hn hx0 hxd0] at hx
    have h1 := mem_f_col hn i hx0
    have h2 := mem_f_col hn i hxd0
    rw [← hx] at h2
    have := huniq (col hn i x, x) ⟨h1, h2⟩
    have e1 : col hn i x = j := (Prod.ext_iff.mp this).1
    exact (Prod.ext_iff.mp this).2

theorem row_RInj (hn : C.Normal) (i : Fin 17) (k : Fin 3) (φ : ZMod 17 → ZMod 17)
    (hφ : ∀ j, φ (C.s 1 j) = C.s k j) : RInj φ (rowFun hn i) (C.u k i) := by
  have key : ∀ x : ZMod 17, x ≠ 0 → φ (rowFun hn i x) = C.s k (col hn i x) := by
    intro x hx
    unfold rowFun
    rw [if_neg hx, hφ]
  refine ⟨?_, ?_⟩
  · intro x x' hx hx' h
    rw [key x hx, key x' hx'] at h
    have hne : x - C.s k (col hn i x) ≠ C.u k i := C.ident_II_ne i k _ x (mem_f_col hn i hx)
    obtain ⟨jt, _, huniq⟩ := C.ident_II i k _ hne
    have e1 := huniq (col hn i x, x) ⟨mem_f_col hn i hx, rfl⟩
    have e2 := huniq (col hn i x', x') ⟨mem_f_col hn i hx', h⟩
    exact (Prod.ext_iff.mp (e1.trans e2.symm)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨⟨j, t⟩, ⟨ht, hzt⟩, _⟩ := C.ident_II i k z hz
      have ht0 : t ≠ 0 := fun h => zero_notMem_f hn i j (h ▸ ht)
      refine ⟨t, ht0, ?_⟩
      rw [key t ht0, col_eq hn i ht]
      exact hzt.symm
    · rintro ⟨x, hx, hxz⟩
      rw [key x hx] at hxz
      rw [← hxz]
      exact C.ident_II_ne i k _ x (mem_f_col hn i hx)

lemma mem_f_of_rowFun (hn : C.Normal) {i j : Fin 17} {x : ZMod 17} (hx : x ≠ 0)
    (h : rowFun hn i x = C.s 1 j) : x ∈ C.f i j := by
  have h1 : rowFun hn i x = C.s 1 (col hn i x) := by
    unfold rowFun; rw [if_neg hx]
  have : col hn i x = j := (bijective_s1 hn).1 (h1.symm.trans h)
  rw [← this]
  exact mem_f_col hn i hx

theorem row_R4 (hn : C.Normal) (i : Fin 17) : R4 (theta hn) (rowFun hn i) := by
  intro α β hαβ
  obtain ⟨j, rfl⟩ := (bijective_s1 hn).2 α
  obtain ⟨j', rfl⟩ := (bijective_s1 hn).2 β
  have hjj : j ≠ j' := fun h => hαβ (by rw [h])
  have hne : ∀ x y : ZMod 17, x ∈ C.f i j → y ∈ C.f i j' → ∀ k, y - x ≠ C.s k j' - C.s k j :=
    fun x y hx hy k => C.ident_VI_ne hjj k i x y hx hy
  refine ⟨?_, ?_⟩
  · intro x y hx hy hxα hyβ
    have hxf := mem_f_of_rowFun hn hx hxα
    have hyf := mem_f_of_rowFun hn hy hyβ
    refine ⟨hne x y hxf hyf 1, ?_⟩
    rw [theta_s1, theta_s1]
    exact hne x y hxf hyf 2
  · intro x y x' y' hx hy hx' hy' hxα hyβ hx'α hy'β hxy
    have hxf := mem_f_of_rowFun hn hx hxα
    have hyf := mem_f_of_rowFun hn hy hyβ
    have hx'f := mem_f_of_rowFun hn hx' hx'α
    have hy'f := mem_f_of_rowFun hn hy' hy'β
    have hY : ∀ k, y - x ≠ C.s k j' - C.s k j := hne x y hxf hyf
    obtain ⟨it, _, huniq⟩ := C.ident_VI hjj (y - x) hY
    have e1 := huniq (i, x) ⟨hxf, by rw [show x + (y - x) = y by ring]; exact hyf⟩
    have e2 := huniq (i, x') ⟨hx'f, by rw [hxy, show x' + (y' - x') = y' by ring]; exact hy'f⟩
    have := (Prod.ext_iff.mp (e1.trans e2.symm)).2
    refine ⟨this, ?_⟩
    have : x = x' := this
    rw [this] at hxy
    linear_combination hxy

theorem isRow_rowFun (hn : C.Normal) (i : Fin 17) :
    IsRow (theta hn) (rowFun hn i) (C.u 1 i) (C.u 2 i) :=
  ⟨rowFun_zero hn i, row_R1 hn i, row_RInj hn i 1 id (fun j => rfl),
    row_RInj hn i 2 (theta hn) (theta_s1 hn), row_R4 hn i⟩

lemma hdelta (hn : C.Normal) {i i' : Fin 17} (hii : i ≠ i') :
    ∀ k : Fin 3, k = 0 → C.u k i - C.u k i' = 0 := by
  rintro k rfl
  rw [hn.2 i, hn.2 i']; ring

theorem compat_rows (hn : C.Normal) {i i' : Fin 17} (hii : i ≠ i') :
    Compat (rowFun hn i) (rowFun hn i') (C.u 1 i) (C.u 2 i) (C.u 1 i') (C.u 2 i') := by
  have d0 : C.u 0 i - C.u 0 i' = 0 := by rw [hn.2 i, hn.2 i']; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    exact C.ident_V_distinct hii (k := 0) (k' := 1) (by decide) (by rw [d0]; exact h)
  · intro h
    exact C.ident_V_distinct hii (k := 0) (k' := 2) (by decide) (by rw [d0]; exact h)
  · intro h
    exact C.ident_V_distinct hii (k := 1) (k' := 2) (by decide) h
  · intro y y' hy hy' hyy
    have hcol : col hn i y = col hn i' y' := by
      have := (rowFun_eq_iff hn (i := i) hy hy)  -- placeholder to keep names
      have h1 : rowFun hn i y = C.s 1 (col hn i y) := by unfold rowFun; rw [if_neg hy]
      have h2 : rowFun hn i' y' = C.s 1 (col hn i' y') := by unfold rowFun; rw [if_neg hy']
      exact (bijective_s1 hn).1 (h1.symm.trans (hyy.trans h2))
    have hf := mem_f_col hn i hy
    have hf' : y' ∈ C.f i' (col hn i y) := by rw [hcol]; exact mem_f_col hn i' hy'
    refine ⟨?_, C.ident_V_ne hii 1 _ y y' hf hf', C.ident_V_ne hii 2 _ y y' hf hf'⟩
    have := C.ident_V_ne hii 0 _ y y' hf hf'
    rwa [d0] at this
  · intro X hX0 hX1 hX2
    have hX : ∀ k : Fin 3, X ≠ C.u k i - C.u k i' := by
      intro k
      fin_cases k
      · simpa [d0] using hX0
      · exact hX1
      · exact hX2
    obtain ⟨⟨j, y⟩, ⟨hy1, hy2⟩, huniq⟩ := C.ident_V hii X hX
    have hy0 : y ≠ 0 := fun h => zero_notMem_f hn i j (h ▸ hy1)
    have hy0' : y - X ≠ 0 := fun h => zero_notMem_f hn i' j (h ▸ hy2)
    refine ⟨(y, y - X), ⟨hy0, hy0', ?_, by ring⟩, ?_⟩
    · show rowFun hn i y = rowFun hn i' (y - X)
      rw [rowFun_of_mem hn hy1, rowFun_of_mem hn hy2]
    · rintro ⟨y1, y1'⟩ ⟨h1, h1', hg, hdiff⟩
      have hcol : col hn i y1 = col hn i' y1' := by
        have e1 : rowFun hn i y1 = C.s 1 (col hn i y1) := by unfold rowFun; rw [if_neg h1]
        have e2 : rowFun hn i' y1' = C.s 1 (col hn i' y1') := by unfold rowFun; rw [if_neg h1']
        exact (bijective_s1 hn).1 (e1.symm.trans (hg.trans e2))
      have hm1 := mem_f_col hn i h1
      have hm2 : y1 - X ∈ C.f i' (col hn i y1) := by
        have : y1 - X = y1' := by linear_combination hdiff
        rw [this, hcol]; exact mem_f_col hn i' h1'
      have := huniq (col hn i y1, y1) ⟨hm1, hm2⟩
      have e : y1 = y := (Prod.ext_iff.mp this).2
      refine Prod.ext e ?_
      show y1' = y - X
      rw [← e]; linear_combination -hdiff
  · intro α β hαβ x y x' y' hx hy hx' hy' hxα hyβ hx'α hy'β hxy
    obtain ⟨j, rfl⟩ := (bijective_s1 hn).2 α
    obtain ⟨j', rfl⟩ := (bijective_s1 hn).2 β
    have hjj : j ≠ j' := fun h => hαβ (by rw [h])
    have hxf := mem_f_of_rowFun hn hx hxα
    have hyf := mem_f_of_rowFun hn hy hyβ
    have hx'f := mem_f_of_rowFun hn hx' hx'α
    have hy'f := mem_f_of_rowFun hn hy' hy'β
    have hY : ∀ k, y - x ≠ C.s k j' - C.s k j := fun k => C.ident_VI_ne hjj k i x y hxf hyf
    obtain ⟨it, _, huniq⟩ := C.ident_VI hjj (y - x) hY
    have e1 := huniq (i, x) ⟨hxf, by rw [show x + (y - x) = y by ring]; exact hyf⟩
    have e2 := huniq (i', x') ⟨hx'f, by rw [hxy, show x' + (y' - x') = y' by ring]; exact hy'f⟩
    exact hii (Prod.ext_iff.mp (e1.trans e2.symm)).1

/-- Bucket lemma: for `x ≠ 0` the map `i ↦ g_i(x)` is a bijection onto `ℤ/17`. -/
theorem bucket (hn : C.Normal) {x : ZMod 17} (hx : x ≠ 0) (α : ZMod 17) :
    ∃! i : Fin 17, rowFun hn i x = α := by
  obtain ⟨j, rfl⟩ := (bijective_s1 hn).2 α
  have hw : -x ≠ -C.s 0 j := by rw [hn.1 j]; simpa using hx
  obtain ⟨⟨i, t⟩, ⟨ht, hxt⟩, huniq⟩ := C.ident_III j 0 (-x) hw
  have ht' : t = x := by rw [hn.2 i] at hxt; linear_combination hxt
  refine ⟨i, ?_, ?_⟩
  · show rowFun hn i x = C.s 1 j
    exact rowFun_of_mem hn (by rw [← ht']; exact ht)
  · intro i' hi'
    have hf := mem_f_of_rowFun hn hx hi'
    have := huniq (i', x) ⟨hf, by rw [hn.2 i']; ring⟩
    exact (Prod.ext_iff.mp this).1

end Coords

/-- If `(⋆_θ)` holds for the net of normal coordinates, we get a contradiction. -/
theorem Coords.false_of_star {pl : ProjectivePlane P L 18} {σ : Collineation pl} {T : Tri pl σ}
    (C : Coords T) (hn : C.Normal) (hstar : Star (Coords.theta hn)) : False := by
  obtain ⟨i0, hi0, _⟩ := Coords.bucket hn (one_ne_zero : (1 : ZMod 17) ≠ 0) 0
  obtain ⟨c, hc, hall⟩ := hstar (Coords.rowFun hn i0) (C.u 1 i0) (C.u 2 i0)
    (Coords.isRow_rowFun hn i0) hi0
  obtain ⟨i1, hi1, _⟩ := Coords.bucket hn (one_ne_zero : (1 : ZMod 17) ≠ 0) c
  have hii : i0 ≠ i1 := by
    intro h
    rw [← h, hi0] at hi1
    exact hc hi1.symm
  exact hall (Coords.rowFun hn i1) (C.u 1 i1) (C.u 2 i1) (Coords.isRow_rowFun hn i1) hi1
    (Coords.compat_rows hn hii)

/-- **Conditional theorem.** If the exhaustive search statement `(⋆_θ)` holds for every normalised
orthomorphism, then a projective plane of order 18 has no collineation of order 17. -/
theorem no_collineation_of_search (hS : SearchHypothesis)
    (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσP : σ.toP ^ 17 = 1) (hσL : σ.toL ^ 17 = 1) (hne : σ.toP ≠ 1) : False := by
  obtain ⟨T⟩ := nonempty_tri pl σ hσP hσL hne
  obtain ⟨C, hs0, hu0, h10, h20⟩ := Coords.exists_normal_coords (T := T) hσP hσL
  have hn : C.Normal := ⟨hs0, hu0⟩
  exact C.false_of_star hn (hS (Coords.theta hn) (Coords.orth0_theta hn h10 h20))

end Plane18
