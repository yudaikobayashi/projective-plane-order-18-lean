import Mathlib

/-!
# The finite problem of the triangle case (definitions)

Orthomorphisms of `ℤ/17` (normalised by `θ(0) = 0`), rows `Rows(θ)` and compatibility of rows, as
in Section "The triangle case" of the paper; and the statement `Star θ` tested by the computer
search.  Rows are functions `g : ZMod 17 → ZMod 17` with `g 0 = 0`; only the values at nonzero
arguments matter.
-/

namespace Plane18

/-- A normalised orthomorphism of `ℤ/17`: `θ` and `θ - id` are bijections and `θ 0 = 0`. -/
def Orth0 (θ : ZMod 17 → ZMod 17) : Prop :=
  Function.Bijective θ ∧ Function.Bijective (fun x => θ x - x) ∧ θ 0 = 0

/-- (R1): the differences `x - x'` of distinct `x, x' ≠ 0` in a common cell are exactly the
nonzero elements, each once. -/
def R1 (g : ZMod 17 → ZMod 17) : Prop :=
  ∀ d : ZMod 17, d ≠ 0 → ∃! x : ZMod 17, x ≠ 0 ∧ x - d ≠ 0 ∧ g x = g (x - d)

/-- (R2) and (R3) in one: `x ↦ x - φ(g x)` is injective on nonzero `x` and misses exactly `u`. -/
def RInj (φ : ZMod 17 → ZMod 17) (g : ZMod 17 → ZMod 17) (u : ZMod 17) : Prop :=
  (∀ x x' : ZMod 17, x ≠ 0 → x' ≠ 0 → x - φ (g x) = x' - φ (g x') → x = x') ∧
  ∀ z : ZMod 17, z ≠ u ↔ ∃ x : ZMod 17, x ≠ 0 ∧ x - φ (g x) = z

/-- (R4): for two different columns the differences `y - x` are pairwise distinct and differ from
`β - α` and `θ β - θ α`. -/
def R4 (θ : ZMod 17 → ZMod 17) (g : ZMod 17 → ZMod 17) : Prop :=
  ∀ α β : ZMod 17, α ≠ β →
    (∀ x y : ZMod 17, x ≠ 0 → y ≠ 0 → g x = α → g y = β →
      y - x ≠ β - α ∧ y - x ≠ θ β - θ α) ∧
    (∀ x y x' y' : ZMod 17, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → g x = α → g y = β →
      g x' = α → g y' = β → y - x = y' - x' → x = x' ∧ y = y')

/-- `g ∈ Rows(θ)`, with `u1 = u^1(g)` and `u2 = u^2(g)`. -/
def IsRow (θ : ZMod 17 → ZMod 17) (g : ZMod 17 → ZMod 17) (u1 u2 : ZMod 17) : Prop :=
  g 0 = 0 ∧ R1 g ∧ RInj id g u1 ∧ RInj θ g u2 ∧ R4 θ g

/-- Compatibility of rows (with `δ_0 = 0`, `δ_k = u^k(g) - u^k(g')`). -/
def Compat (g g' : ZMod 17 → ZMod 17) (u1 u2 u1' u2' : ZMod 17) : Prop :=
  (0 ≠ u1 - u1' ∧ 0 ≠ u2 - u2' ∧ u1 - u1' ≠ u2 - u2') ∧
  (∀ y y' : ZMod 17, y ≠ 0 → y' ≠ 0 → g y = g' y' →
    y - y' ≠ 0 ∧ y - y' ≠ u1 - u1' ∧ y - y' ≠ u2 - u2') ∧
  (∀ X : ZMod 17, X ≠ 0 → X ≠ u1 - u1' → X ≠ u2 - u2' →
    ∃! yy : ZMod 17 × ZMod 17, yy.1 ≠ 0 ∧ yy.2 ≠ 0 ∧ g yy.1 = g' yy.2 ∧ yy.1 - yy.2 = X) ∧
  (∀ α β : ZMod 17, α ≠ β → ∀ x y x' y' : ZMod 17, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 →
    g x = α → g y = β → g' x' = α → g' y' = β → y - x ≠ y' - x')

/-- The statement `(⋆_θ)` tested by the computer search: for every row `g` with `g(1) = 0` there
is `c ≠ 0` such that no row `g'` with `g'(1) = c` is compatible with `g`. -/
def Star (θ : ZMod 17 → ZMod 17) : Prop :=
  ∀ (g : ZMod 17 → ZMod 17) (u1 u2 : ZMod 17), IsRow θ g u1 u2 → g 1 = 0 →
    ∃ c : ZMod 17, c ≠ 0 ∧ ∀ (g' : ZMod 17 → ZMod 17) (u1' u2' : ZMod 17),
      IsRow θ g' u1' u2' → g' 1 = c → ¬ Compat g g' u1 u2 u1' u2'

/-- The exhaustive computer search of the paper, as a hypothesis: `(⋆_θ)` holds for every
normalised orthomorphism (the search checked one representative of each of the `58161` classes under
the symmetry group; the passage from representatives to all normalised orthomorphisms uses the
symmetry proposition, which is not formalised here). -/
def SearchHypothesis : Prop := ∀ θ : ZMod 17 → ZMod 17, Orth0 θ → Star θ

end Plane18
