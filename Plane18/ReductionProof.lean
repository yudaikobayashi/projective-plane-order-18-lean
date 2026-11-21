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

end Coords

end Plane18
