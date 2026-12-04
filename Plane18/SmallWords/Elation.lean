import Plane18.SmallWords.W30

/-!
# Lemma `tarry` and Corollary `elgroup` of `small-words.tex`: the combinatorial core

Lemma `tarry`: a plane of order `18` has no group `E ≅ C₃²` of elations with a common centre `Q`
and four distinct axes.  Corollary `elgroup`: the elations with a given centre have a common axis.

As in `W30.lean`, **Tarry's theorem** enters only as the hypothesis `tarry : TarryStatement`
(no axiom is added).  The projective plane and the elations are not modelled here: their
geometric properties enter as explicit hypotheses on abstract group actions.

* **(a) Orthogonal array → Tarry** (`false_of_four_labelings`).  Four maps `α → Fin 6` any two
  of which are jointly bijective onto `Fin 6 × Fin 6` (an `OA(36,4,6,2)`) give two orthogonal
  Latin squares of order `6`; under `TarryStatement` this is `False`.
* **(b) Orbit counting.**
  - `card_orbits_eq_six`: `|E| = 9`, every point stabilizer equal to a fixed `K` with `|K| = 3`,
    and `18` points give `6` orbits (the `6` orbits of `E` on `L_i ∖ {Q}`);
  - `orbitPair_bijective`: if `m ↦ (φ m, ψ m)` is an equivariant bijection `M → X × Y`, a subgroup
    `A` fixes `X` pointwise, `B` fixes `Y` pointwise and `E = A B`, then the `E`-orbits on `M`
    correspond bijectively to pairs (orbit on `X`, orbit on `Y`) (exactly one line orbit maps to
    each pair of point orbits);
  - `exists_mul_of_card_nine`: in a commutative group of order `9`, two distinct subgroups of order
    `3` satisfy `E = A B`;
  - `false_of_elation_action`: the whole of Lemma `tarry` for an abstract action of `C₃²`, with
    the geometry as hypotheses (see the docstring).
* **(c) Corollary `elgroup`, group-theoretic step** (`axis_eq_of_pGroup`).  In a finite `3`-group
  in which every non-identity element has an "axis", such that elements with a common axis
  multiply to an element with that axis (or to `1`), and no `C₃² = ⟨a, b⟩` has the four distinct
  axes `a, b, ab, ab²` (Lemma `tarry`), all non-identity elements have the same axis.
-/

open Function

namespace Plane18

namespace Elation

/-! ### (a) An `OA(36,4,6,2)` gives two orthogonal Latin squares of order `6` -/

/-- **Lemma `tarry`, last step.**  Four labelings `f i : α → Fin 6` of the line orbits such that
any two of them are jointly bijective onto `Fin 6 × Fin 6` contradict Tarry's theorem. -/
theorem false_of_four_labelings (tarry : TarryStatement) {α : Type*} (f : Fin 4 → α → Fin 6)
    (hf : ∀ i k, i ≠ k → Bijective fun x => (f i x, f k x)) : False := by
  let e : α ≃ Fin 6 × Fin 6 := Equiv.ofBijective _ (hf 0 1 (by decide))
  have h0 : ∀ p, f 0 (e.symm p) = p.1 := fun p => congrArg Prod.fst (e.apply_symm_apply p)
  have h1 : ∀ p, f 1 (e.symm p) = p.2 := fun p => congrArg Prod.snd (e.apply_symm_apply p)
  have key : ∀ a b, a ≠ b → ∀ p q, f a (e.symm p) = f a (e.symm q) →
      f b (e.symm p) = f b (e.symm q) → p = q := fun a b hab p q ha hb =>
    e.symm.injective ((hf a b hab).1 (Prod.ext ha hb))
  refine tarry (fun i j => f 2 (e.symm (i, j))) (fun i j => f 3 (e.symm (i, j)))
    ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
  · intro i j j' h
    exact congrArg Prod.snd (key 0 2 (by decide) (i, j) (i, j') (by rw [h0, h0]) h)
  · intro j i i' h
    exact congrArg Prod.fst (key 1 2 (by decide) (i, j) (i', j) (by rw [h1, h1]) h)
  · intro i j j' h
    exact congrArg Prod.snd (key 0 3 (by decide) (i, j) (i, j') (by rw [h0, h0]) h)
  · intro j i i' h
    exact congrArg Prod.fst (key 1 3 (by decide) (i, j) (i', j) (by rw [h1, h1]) h)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    exact key 2 3 (by decide) (i, j) (i', j') (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### (b) The group-action counting -/

section Action

open MulAction

variable {E : Type*} [Group E]

/-- `|E| = 9`, every point stabilizer equal to `K` with `|K| = 3`, and `|X| = 18`: there are
exactly `6` orbits. -/
theorem card_orbits_eq_six [Fintype E] {X : Type*} [MulAction E X] [Fintype X] (K : Subgroup E)
    (hE : Fintype.card E = 9) (hK : Nat.card K = 3) (hX : Fintype.card X = 18)
    (hstab : ∀ x : X, stabilizer E x = K) :
    Nat.card (orbitRel.Quotient E X) = 6 := by
  classical
  have hs : ∀ x : X, Fintype.card (stabilizer E x) = 3 := by
    intro x; rw [← Nat.card_eq_fintype_card, hstab x, hK]
  have h := card_eq_sum_card_group_div_card_stabilizer E X
  have h2 : ∀ ω : orbitRel.Quotient E X,
      Fintype.card E / Fintype.card (stabilizer E ω.out) = 3 := fun ω => by rw [hs, hE]
  rw [Finset.sum_congr rfl (fun ω _ => h2 ω), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hX, Fintype.card_eq_nat_card] at h
  omega

/-- The map induced on orbits by an equivariant map. -/
def orbitMap {M X : Type*} [MulAction E M] [MulAction E X] (φ : M → X)
    (hφ : ∀ (g : E) m, φ (g • m) = g • φ m) : orbitRel.Quotient E M → orbitRel.Quotient E X :=
  Quotient.map φ fun a b h => by
    obtain ⟨g, rfl⟩ : a ∈ orbit E b := orbitRel_apply.mp h
    exact orbitRel_apply.mpr ⟨g, (hφ g b).symm⟩

lemma orbitMap_mk {M X : Type*} [MulAction E M] [MulAction E X] (φ : M → X)
    (hφ : ∀ (g : E) m, φ (g • m) = g • φ m) (m : M) :
    orbitMap φ hφ (Quotient.mk _ m) = Quotient.mk _ (φ m) := rfl

/-- **Exactly one line orbit for each pair of point orbits.**  Let `m ↦ (φ m, ψ m)` be an
`E`-equivariant bijection `M → X × Y` (a line `m ∌ Q` ↦ its points on `L_i`, `L_k`).  If `A`
fixes `X` pointwise, `B` fixes `Y` pointwise and every element of `E` is a product `a b`, then
the induced map from `E`-orbits on `M` to pairs of orbits is bijective. -/
theorem orbitPair_bijective {M X Y : Type*} [MulAction E M] [MulAction E X] [MulAction E Y]
    (φ : M → X) (ψ : M → Y) (hφ : ∀ (g : E) m, φ (g • m) = g • φ m)
    (hψ : ∀ (g : E) m, ψ (g • m) = g • ψ m) (hbij : Bijective fun m => (φ m, ψ m))
    (A B : Subgroup E) (hA : ∀ a ∈ A, ∀ x : X, a • x = x) (hB : ∀ b ∈ B, ∀ y : Y, b • y = y)
    (hAB : ∀ g : E, ∃ a ∈ A, ∃ b ∈ B, g = a * b) :
    Bijective fun ω => (orbitMap φ hφ ω, orbitMap ψ hψ ω) := by
  constructor
  · rintro ⟨m⟩ ⟨m'⟩ h
    change (Quotient.mk _ (φ m), Quotient.mk _ (ψ m))
      = (Quotient.mk _ (φ m'), Quotient.mk _ (ψ m')) at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    obtain ⟨g, hg⟩ : ∃ g : E, g • φ m' = φ m := Quotient.exact h1
    obtain ⟨g', hg'⟩ : ∃ g : E, g • ψ m' = ψ m := Quotient.exact h2
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    obtain ⟨a', ha', b', hb', rfl⟩ := hAB g'
    have e1 : φ ((a' * b) • m') = φ m := by
      rw [hφ, mul_smul, hA a' ha', ← hg, mul_smul, hA a ha]
    have e2 : ψ ((a' * b) • m') = ψ m := by
      rw [hψ, mul_smul, hB b hb, ← hg', mul_smul, hB b' hb']
    have : (a' * b) • m' = m := hbij.1 (Prod.ext e1 e2)
    exact Quotient.sound (orbitRel_apply.mpr ⟨a' * b, this⟩)
  · rintro ⟨⟨x⟩, ⟨y⟩⟩
    obtain ⟨m, hm⟩ := hbij.2 (x, y)
    refine ⟨Quotient.mk _ m, ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hm
    simp only at h1 h2
    show (Quotient.mk _ (φ m), Quotient.mk _ (ψ m)) = _
    rw [h1, h2]; rfl

/-- In a commutative group of order `9`, two distinct subgroups of order `3` generate it, and
every element is a product `a b`. -/
theorem exists_mul_of_card_nine {E : Type*} [CommGroup E] [Finite E] (hE : Nat.card E = 9)
    (A B : Subgroup E) (hA : Nat.card A = 3) (hB : Nat.card B = 3) (hAB : A ≠ B) :
    ∀ g : E, ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
  have htop : A ⊔ B = ⊤ := by
    have h9 := Subgroup.card_subgroup_dvd_card (A ⊔ B)
    have h3 := Subgroup.card_dvd_of_le (le_sup_left : A ≤ A ⊔ B)
    rw [hE] at h9; rw [hA] at h3
    have hle := Nat.le_of_dvd (by norm_num) h9
    have hcases : Nat.card (A ⊔ B : Subgroup E) = 3 ∨ Nat.card (A ⊔ B : Subgroup E) = 9 := by
      interval_cases h : Nat.card (A ⊔ B : Subgroup E) <;> simp_all
    rcases hcases with h | h
    · exfalso
      have hA' : A = A ⊔ B := Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [h, hA])
      have hB' : B = A ⊔ B := Subgroup.eq_of_le_of_card_ge le_sup_right (by rw [h, hB])
      exact hAB (hA'.trans hB'.symm)
    · exact (Subgroup.card_eq_iff_eq_top _).mp (h.trans hE.symm)
  intro g
  have hg : g ∈ A ⊔ B := htop ▸ Subgroup.mem_top g
  obtain ⟨a, ha, b, hb, h⟩ := Subgroup.mem_sup.mp hg
  exact ⟨a, ha, b, hb, h.symm⟩

/-- **Lemma `tarry`** for an abstract action, with the geometry as hypotheses.

`E ≅ C₃²` (commutative of order `9`) with its four subgroups `K j` of order `3` (the elations
with axis `L_j`); `M` = the lines not through `Q`; `X j` = the `18` points of `L_j` other than
`Q`; `φ j m` = the point `m ∩ L_j`.  Hypotheses taken from the geometry:
* `hbij`: a line `m ∌ Q` is determined by its points on `L_i` and `L_k`, and any two such points
  span a line not through `Q`;
* `hstab`: the stabilizer of a point of `L_j ∖ {Q}` in `E` is exactly `K j` (an elation fixes
  only the points of its axis, and distinct axes through `Q` meet only in `Q`).
Then Tarry's theorem gives a contradiction. -/
theorem false_of_elation_action (tarry : TarryStatement) {E : Type*} [CommGroup E] [Fintype E]
    (hE : Fintype.card E = 9) (K : Fin 4 → Subgroup E) (hK : ∀ j, Nat.card (K j) = 3)
    (hKne : ∀ i k, i ≠ k → K i ≠ K k)
    {M : Type*} [MulAction E M] (X : Fin 4 → Type*) [∀ j, MulAction E (X j)]
    [∀ j, Fintype (X j)] (hX : ∀ j, Fintype.card (X j) = 18)
    (φ : ∀ j, M → X j) (hφ : ∀ j (g : E) m, φ j (g • m) = g • φ j m)
    (hbij : ∀ i k, i ≠ k → Bijective fun m => (φ i m, φ k m))
    (hstab : ∀ j (x : X j), stabilizer E x = K j) : False := by
  have hfix : ∀ j, ∀ a ∈ K j, ∀ x : X j, a • x = x := by
    intro j a ha x
    rw [← hstab j x] at ha
    exact ha
  have hsix : ∀ j, Nat.card (orbitRel.Quotient E (X j)) = 6 := fun j =>
    card_orbits_eq_six (K j) hE (hK j) (hX j) (hstab j)
  have eq : ∀ j, Nonempty (orbitRel.Quotient E (X j) ≃ Fin 6) := fun j =>
    ⟨Finite.equivFinOfCardEq (hsix j)⟩
  let e : ∀ j, orbitRel.Quotient E (X j) ≃ Fin 6 := fun j => (eq j).some
  refine false_of_four_labelings tarry (α := orbitRel.Quotient E M)
    (fun j ω => e j (orbitMap (φ j) (hφ j) ω)) fun i k hik => ?_
  have hb := orbitPair_bijective (φ i) (φ k) (hφ i) (hφ k) (hbij i k hik) (K i) (K k)
    (hfix i) (hfix k)
    (exists_mul_of_card_nine (by rw [Nat.card_eq_fintype_card, hE]) _ _ (hK i) (hK k)
      (hKne i k hik))
  exact ((e i).prodCongr (e k)).bijective.comp hb

end Action

/-! ### (c) Corollary `elgroup`: all elations with a given centre have one axis -/

section Axis

variable {P : Type*} [Group P] {α : Type*} (axis : P → α)

/-- Hypothesis on `axis`: elements with a common axis multiply to an element with that axis
(the `(Q, L)`-elations together with the identity form a group). -/
def AxisMul : Prop :=
  ∀ x y : P, x ≠ 1 → y ≠ 1 → axis x = axis y → x * y ≠ 1 → axis (x * y) = axis x

/-- Lemma `tarry` in group-theoretic form: no `C₃² = ⟨a, b⟩` whose four subgroups of order `3`,
generated by `a`, `b`, `ab`, `ab²`, have pairwise distinct axes. -/
def NoFourAxes : Prop :=
  ∀ a b : P, Commute a b → orderOf a = 3 → orderOf b = 3 → a ∉ Subgroup.zpowers b →
    ¬ (axis a ≠ axis b ∧ axis a ≠ axis (a * b) ∧ axis a ≠ axis (a * b * b) ∧
      axis b ≠ axis (a * b) ∧ axis b ≠ axis (a * b * b) ∧ axis (a * b) ≠ axis (a * b * b))

variable {axis}

/-- The elements with axis `l`, together with `1`, form a subgroup (in a finite group). -/
def axisSubgroup [Finite P] (h : AxisMul axis) (l : α) : Subgroup P where
  carrier := {g | g = 1 ∨ axis g = l}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · left; simp
    · right; simpa using hy
    · right; simpa using hx
    · by_cases hx1 : x = 1
      · subst hx1; right; simpa using hy
      by_cases hy1 : y = 1
      · subst hy1; right; simpa using hx
      by_cases hxy : x * y = 1
      · left; exact hxy
      right; rw [h x y hx1 hy1 (hx.trans hy.symm) hxy, hx]
  inv_mem' := by
    rintro x (rfl | hx)
    · left; simp
    by_cases hx1 : x = 1
    · subst hx1; left; simp
    right
    -- `x⁻¹ = x ^ k` with `k = orderOf x - 1`, and all nontrivial powers of `x` have axis `l`
    have pw : ∀ k : ℕ, x ^ (k + 1) ≠ 1 → axis (x ^ (k + 1)) = axis x := by
      intro k
      induction k with
      | zero => intro; simp
      | succ k ih =>
        intro hk
        by_cases hk1 : x ^ (k + 1) = 1
        · rw [pow_succ, hk1, one_mul]
        rw [pow_succ, h _ _ hk1 hx1 (ih hk1) (by rwa [← pow_succ]), ih hk1]
    have ho : 0 < orderOf x := orderOf_pos x
    have h1 : orderOf x ≠ 1 := fun h1 => hx1 (orderOf_eq_one_iff.mp h1)
    obtain ⟨k, hk⟩ : ∃ k, orderOf x = k + 2 := ⟨orderOf x - 2, by omega⟩
    have hinv : x⁻¹ = x ^ (k + 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', ← hk, pow_orderOf_eq_one]
    rw [hinv, pw k (by rw [← hinv]; simpa using hx1), hx]

lemma mem_axisSubgroup [Finite P] (h : AxisMul axis) {l : α} {g : P} (hg : g ≠ 1) :
    g ∈ axisSubgroup h l ↔ axis g = l := by
  change g = 1 ∨ axis g = l ↔ _
  simp [hg]

lemma mem_of_eq {S : Subgroup P} {g g' : P} (e : g = g') (hg' : g' ∈ S) : g ∈ S := by
  rw [e]; exact hg'

/-- If two of `a, z, az, az²` have the same axis, then `a` and `z` have the same axis. -/
lemma axis_eq_of_pair [Finite P] (h : AxisMul axis) {a z : P} (ha : a ≠ 1) (hz : z ≠ 1)
    (x y : P) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : axis x = axis y)
    (hgen : a ∈ Subgroup.closure {x, y} ∧ z ∈ Subgroup.closure {x, y}) : axis a = axis z := by
  have hcl : Subgroup.closure {x, y} ≤ axisSubgroup h (axis x) := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact (mem_axisSubgroup h hx).mpr rfl
    · exact (mem_axisSubgroup h hy).mpr hxy.symm
  rw [(mem_axisSubgroup h ha).mp (hcl hgen.1), (mem_axisSubgroup h hz).mp (hcl hgen.2)]

/-- **Corollary `elgroup`, group-theoretic step.**  In a finite `3`-group `P` in which every
non-identity element has an axis, elements with a common axis multiply to an element with that
axis or to `1` (`AxisMul`), and no `C₃²` has four distinct axes (`NoFourAxes`, from Lemma
`tarry`), all non-identity elements have the same axis. -/
theorem axis_eq_of_pGroup [Finite P] (hP : IsPGroup 3 P) (h : AxisMul axis)
    (hT : NoFourAxes axis) : ∀ x y : P, x ≠ 1 → y ≠ 1 → axis x = axis y := by
  intro x y hx hy
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Nontrivial P := ⟨⟨x, 1, hx⟩⟩
  -- a central element `z` of order `3`
  obtain ⟨z, hzc, hz3⟩ : ∃ z ∈ Subgroup.center P, orderOf z = 3 := by
    have := hP.center_nontrivial
    obtain ⟨n, hn, hcard⟩ := (hP.to_subgroup (Subgroup.center P)).nontrivial_iff_card.mp ‹_›
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) 3
      (by rw [hcard]; exact dvd_pow_self 3 (by omega))
    exact ⟨w, w.2, by rw [Subgroup.orderOf_coe]; exact hw⟩
  have hz1 : z ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hz3; omega
  have hzpow : z ^ 3 = 1 := by rw [← hz3]; exact pow_orderOf_eq_one z
  -- every element of order `3` has the axis of `z`
  have h3 : ∀ a : P, orderOf a = 3 → axis a = axis z := by
    intro a ha3
    have ha1 : a ≠ 1 := fun h1 => by rw [h1, orderOf_one] at ha3; omega
    by_cases hin : a ∈ Subgroup.zpowers z
    · have hle : Subgroup.zpowers z ≤ axisSubgroup h (axis z) := by
        rw [Subgroup.zpowers_le]; exact (mem_axisSubgroup h hz1).mpr rfl
      exact (mem_axisSubgroup h ha1).mp (hle hin)
    have hcomm : Commute a z := (Subgroup.mem_center_iff.mp hzc) a
    have haz : a * z ≠ 1 := fun e => hin (by
      have e' := mul_eq_one_iff_eq_inv.mp e
      rw [e']; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers z))
    have hazz : a * z * z ≠ 1 := fun e => hin (by
      have e' := mul_eq_one_iff_eq_inv.mp (show a * (z * z) = 1 by rwa [mul_assoc] at e)
      rw [e']
      exact Subgroup.inv_mem _
        (Subgroup.mul_mem _ (Subgroup.mem_zpowers z) (Subgroup.mem_zpowers z)))
    have hzz : (z * z)⁻¹ = z := by
      rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ, hzpow]
    by_contra hne
    refine hT a z hcomm ha3 hz3 hin ⟨hne, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hxy <;> apply hne
    · -- `a`, `az`
      refine axis_eq_of_pair h ha1 hz1 a (a * z) ha1 haz hxy
        ⟨Subgroup.subset_closure (by simp), ?_⟩
      have : z = a⁻¹ * (a * z) := by group
      refine mem_of_eq this ?_
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))
    · -- `a`, `az²`
      refine axis_eq_of_pair h ha1 hz1 a (a * z * z) ha1 hazz hxy
        ⟨Subgroup.subset_closure (by simp), ?_⟩
      have : z = (a⁻¹ * (a * z * z))⁻¹ := by
        rw [show a⁻¹ * (a * z * z) = z * z by group, hzz]
      refine mem_of_eq this ?_
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp)))
    · -- `z`, `az`
      refine axis_eq_of_pair h ha1 hz1 z (a * z) hz1 haz hxy
        ⟨?_, Subgroup.subset_closure (by simp)⟩
      have : a = a * z * z⁻¹ := by group
      refine mem_of_eq this ?_
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    · -- `z`, `az²`
      refine axis_eq_of_pair h ha1 hz1 z (a * z * z) hz1 hazz hxy
        ⟨?_, Subgroup.subset_closure (by simp)⟩
      have : a = a * z * z * z⁻¹ * z⁻¹ := by group
      refine mem_of_eq this ?_
      have hzc' : z⁻¹ ∈ Subgroup.closure ({z, a * z * z} : Set P) :=
        Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hzc') hzc'
    · -- `az`, `az²`
      refine axis_eq_of_pair h ha1 hz1 (a * z) (a * z * z) haz hazz hxy ?_
      have hzc' : z ∈ Subgroup.closure ({a * z, a * z * z} : Set P) := by
        have : z = (a * z)⁻¹ * (a * z * z) := by group
        refine mem_of_eq this ?_
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
          (Subgroup.subset_closure (by simp))
      refine ⟨?_, hzc'⟩
      have : a = a * z * z⁻¹ := by group
      refine mem_of_eq this ?_
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.inv_mem _ hzc')
  -- every non-identity element has the axis of a power of order `3`
  have hall : ∀ x : P, x ≠ 1 → axis x = axis z := by
    intro x hx
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hP) x
    have hk0 : k ≠ 0 := by
      rintro rfl; exact hx (orderOf_eq_one_iff.mp (by simpa using hk))
    have hdvd : 3 ∣ orderOf x := by rw [hk]; exact dvd_pow_self 3 hk0
    have hn0 : orderOf x / 3 ≠ 0 := by
      have := Nat.le_of_dvd (orderOf_pos x) hdvd; omega
    have hpo : orderOf (x ^ (orderOf x / 3)) = 3 := by
      rw [orderOf_pow_of_dvd hn0 (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd (orderOf_pos x).ne']
    have hp1 : x ^ (orderOf x / 3) ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hpo; omega
    have hmem : x ^ (orderOf x / 3) ∈ axisSubgroup h (axis x) :=
      Subgroup.pow_mem _ ((mem_axisSubgroup h hx).mpr rfl) _
    rw [← (mem_axisSubgroup h hp1).mp hmem]
    exact h3 _ hpo
  rw [hall x hx, hall y hy]

end Axis

end Elation

end Plane18
