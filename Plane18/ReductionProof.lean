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

end Coords

end Plane18
