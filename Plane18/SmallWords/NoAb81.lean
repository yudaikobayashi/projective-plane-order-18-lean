import Plane18.SmallWords.Par9

/-!
# Theorem `noab81` of `small-words.tex`: the counting and group-theoretic parts

Theorem `noab81`: a plane `Π` of order `18` admits no abelian collineation group of order `81`;
consequently every `3`-subgroup of `Aut Π` has order at most `3⁶`.

The plane is not modelled.  The group `E` (commutative, `|E| = 81`) acts on a type `X` of
`343` points; the axis `M` (`19` points) with the common centre `Q ∈ M` and the geometric facts
used in the proof enter as the fields of `Setting`:

* `Q_fixed`, `M_inv`: `E` fixes `Q` and `M` (all centres equal `Q`, `M = ℓ_g` is `E`-fixed);
* `stab_dvd`: for `X ∈ M ∖ {Q}`, `|E_X|` divides `18` (`E_X` is semiregular on the `18` lines
  through `X` other than `M`, as `E` is semiregular on the lines not through `Q`);
* `flag`: an element of order `3` fixing two points of `M` has all its fixed points on `M`
  (its fixed points lie on its axis `ℓ_g`, which is then `M`);
* `coll`: an element of order `3` fixes `1`, `7`, `13` or `19` points (Lemma `coll`);
* `kernel`: at most `3` elements of `E` fix `M` pointwise.

**About `kernel`.**  The elements of `E` fixing `M` pointwise are `(Q, M)`-elations (homologies
have order dividing `17`), and the `(Q, M)`-elations form a group of order dividing `18`.  This
alone bounds the kernel by `9`, not `3`; the bound `3` is what the proof in `small-words.tex`
uses ("`A₁` has only one subgroup of order `3`", and "an elation of order `9` is impossible").
It follows from Corollary `elgroup` (which uses Tarry's theorem) only if that corollary also
excludes an elementary abelian `(Q, M)`-elation group of order `9`; see `agents/lean_noab81.md`.

Formalized here:
* `stab_orb`: `|E_X| = 9` and `|E · X| = 9` for `X ∈ M ∖ {Q}`, so `M ∖ {Q} = O₁ ∪ O₂`;
* `fixes_M_of_order3`: an element of order `3` of `A₁ = E_{x₁}` fixes `M` pointwise
  (else it would fix exactly `{Q} ∪ O₁`, `10` points);
* `exists_order_nine`: `A₁` contains an element `a` of order `9`
  (`isCyclic_of_card_nine` is the general statement "order `9` with a unique subgroup of order
  `3` is cyclic");
* `count_eq`: for this `a`, `⟨a⟩` has `49` point orbits (Burnside: `343 + 2·19 + 6·10 = 49·9`),
  of which `10` are fixed points of `a`; so `s = 39` orbits have stabilizer inside `⟨a³⟩`;
* `false_of_par9`, `false_of_gram`: with Lemma `par9` (`s` even) this is a contradiction;
* `le_six_of_no_abelian_81`: if a group of order `3^m` has an abelian subgroup of order `3^k`
  with `m ≤ k(k+1)/2` (Burnside's bound, not in Mathlib, assumed) and none of order `81`,
  then `m ≤ 6`.
-/

open MulAction Finset

set_option linter.unusedSectionVars false

namespace Plane18

namespace NoAb81

/-! ## Group theory -/

section GroupTheory

/-- A group of order `9` with a unique subgroup of order `3` is cyclic. -/
theorem isCyclic_of_card_nine {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 9)
    (huniq : ∀ H K : Subgroup G, Nat.card H = 3 → Nat.card K = 3 → H = K) : IsCyclic G := by
  by_contra hc
  have hord : ∀ g : G, g ≠ 1 → orderOf g = 3 := by
    intro g hg
    have h9 : orderOf g ∣ 9 := hG ▸ orderOf_dvd_natCard g
    have hne9 : orderOf g ≠ 9 := fun h => hc (isCyclic_of_orderOf_eq_card g (by rw [h, hG]))
    have hne1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
    have hle : orderOf g ≤ 9 := Nat.le_of_dvd (by norm_num) h9
    interval_cases h : orderOf g <;> first | rfl | omega
  obtain ⟨g, hg⟩ : ∃ g : G, g ≠ 1 := by
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne 1
  have hcard : ∀ x : G, x ≠ 1 → Nat.card (Subgroup.zpowers x) = 3 := fun x hx => by
    rw [Nat.card_zpowers, hord x hx]
  obtain ⟨h, hh⟩ : ∃ h : G, h ∉ Subgroup.zpowers g := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hcon x
    have := hcard g hg
    rw [htop, Subgroup.card_top, hG] at this
    omega
  have hh1 : h ≠ 1 := fun e => hh (e ▸ Subgroup.one_mem _)
  have := huniq _ _ (hcard h hh1) (hcard g hg)
  exact hh (this ▸ Subgroup.mem_zpowers h)

/-- **Consequence in Theorem `noab81`.**  If a group of order `3^m` has an abelian subgroup of
order `3^k` with `m ≤ k(k+1)/2` (Burnside's bound, assumed as `hburn`) and no abelian subgroup
of order `81`, then `m ≤ 6`. -/
theorem le_six_of_no_abelian_81 {G : Type*} [Group G] [Finite G] (m : ℕ)
    (hG : Nat.card G = 3 ^ m)
    (hburn : Nat.card G = 3 ^ m → ∃ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
      ∃ k, Nat.card H = 3 ^ k ∧ m ≤ k * (k + 1) / 2)
    (hno : ∀ H : Subgroup G, Nat.card H = 81 → ¬ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : m ≤ 6 := by
  obtain ⟨H, hcomm, k, hk, hm⟩ := hburn hG
  have hk3 : k ≤ 3 := by
    by_contra hk4
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hdvd : 3 ^ 4 ∣ Nat.card H := hk ▸ pow_dvd_pow 3 (by omega)
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 3 hdvd
    apply hno (K.map H.subtype)
    · rw [Subgroup.card_map_of_injective H.subtype_injective, hK]; norm_num
    · rintro x ⟨x', -, rfl⟩ y ⟨y', -, rfl⟩
      exact hcomm _ x'.2 _ y'.2
  interval_cases k <;> omega

end GroupTheory

/-! ## The action -/

section Action

variable {E : Type*} [CommGroup E] [Fintype E] [DecidableEq E]
  {X : Type*} [MulAction E X] [Fintype X] [DecidableEq X]

variable (X) in
/-- The fixed points of `g`. -/
def fix (g : E) : Finset X := univ.filter fun x => g • x = x

variable (E) in
/-- The `E`-orbit of `x`. -/
def orb (x : X) : Finset X := univ.image fun g : E => g • x

lemma mem_fix {g : E} {x : X} : x ∈ fix X g ↔ g • x = x := by simp [fix]

lemma mem_orb {x y : X} : y ∈ orb E x ↔ ∃ g : E, g • x = y := by simp [orb]

/-- In a commutative group the fixed set of `g` is `E`-invariant. -/
lemma smul_fixed {g : E} {x : X} (h : g • x = x) (k : E) : g • k • x = k • x := by
  rw [smul_smul, mul_comm, ← smul_smul, h]

lemma fixed_of_mem_orb {g : E} {x y : X} (h : g • x = x) (hy : y ∈ orb E x) : g • y = y := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hy
  exact smul_fixed h k

lemma fixed_of_fixed_mem_orb {g : E} {x y : X} (hy : y ∈ orb E x) (h : g • y = y) :
    g • x = x := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hy
  have := smul_fixed h k⁻¹
  rwa [inv_smul_smul] at this

lemma pow_fixed {g : E} {x : X} (h : g • x = x) (m : ℕ) : g ^ m • x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_smul, h, ih]

lemma fix_subset_fix_pow (g : E) (m : ℕ) : fix X g ⊆ fix X (g ^ m) := fun _ hx =>
  mem_fix.mpr (pow_fixed (mem_fix.mp hx) m)

/-- Orbit–stabilizer. -/
lemma card_orb_mul_card_stab (x : X) :
    (orb E x).card * Nat.card (stabilizer E x) = Fintype.card E := by
  have h1 : orbit E x = ↑(orb E x) := by ext y; simp [orb, mem_orbit_iff]
  have h2 := index_stabilizer E x
  rw [h1, Set.ncard_coe_finset] at h2
  rw [← h2, mul_comm, Subgroup.card_mul_index, Nat.card_eq_fintype_card]

lemma card_stab_eq (x : X) :
    (univ.filter fun g : E => g • x = x).card = Nat.card (stabilizer E x) := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp [mem_stabilizer_iff])

lemma natCard_fixedBy (a : E) (g : Subgroup.zpowers a) :
    Nat.card (fixedBy X g) = (fix X (g : E)).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    simp [mem_fix, mem_fixedBy, Subgroup.smul_def])

end Action

/-! ## The setting of Theorem `noab81` -/

/-- The data of the proof of Theorem `noab81`, after the geometric reductions (see the module
docstring). -/
structure Setting (E X : Type*) [CommGroup E] [Fintype E] [MulAction E X] [Fintype X]
    [DecidableEq X] where
  /-- the common axis `M = ℓ_g` -/
  M : Finset X
  /-- the common centre -/
  Q : X
  hQ : Q ∈ M
  card_M : M.card = 19
  card_X : Fintype.card X = 343
  card_E : Fintype.card E = 81
  Q_fixed : ∀ g : E, g • Q = Q
  M_inv : ∀ g : E, ∀ x ∈ M, g • x ∈ M
  stab_dvd : ∀ x ∈ M, x ≠ Q → Nat.card (stabilizer E x) ∣ 18
  flag : ∀ g : E, orderOf g = 3 → ∀ x ∈ M, ∀ y ∈ M, x ≠ y → g • x = x → g • y = y →
    fix X g ⊆ M
  coll : ∀ g : E, orderOf g = 3 →
    (fix X g).card = 1 ∨ (fix X g).card = 7 ∨ (fix X g).card = 13 ∨ (fix X g).card = 19
  kernel : (univ.filter fun g : E => ∀ x ∈ M, g • x = x).card ≤ 3

namespace Setting

variable {E : Type*} [CommGroup E] [Fintype E] [DecidableEq E]
  {X : Type*} [MulAction E X] [Fintype X] [DecidableEq X] (S : Setting E X)

lemma card_erase : (S.M.erase S.Q).card = 18 := by
  rw [card_erase_of_mem S.hQ, S.card_M]

lemma orb_subset {x : X} (hx : x ∈ S.M) (hxQ : x ≠ S.Q) : orb E x ⊆ S.M.erase S.Q := by
  intro y hy
  obtain ⟨g, rfl⟩ := mem_orb.mp hy
  refine mem_erase.mpr ⟨fun h => hxQ ?_, S.M_inv g x hx⟩
  have := congrArg (g⁻¹ • ·) h
  simpa [S.Q_fixed] using this

/-- For `X ∈ M ∖ {Q}`: `|E_X| = 9` and the orbit has `9` points. -/
lemma stab_orb {x : X} (hx : x ∈ S.M) (hxQ : x ≠ S.Q) :
    Nat.card (stabilizer E x) = 9 ∧ (orb E x).card = 9 := by
  have h1 := card_orb_mul_card_stab (E := E) x
  rw [S.card_E] at h1
  have h2 := card_le_card (S.orb_subset hx hxQ)
  rw [S.card_erase] at h2
  have h3 := S.stab_dvd x hx hxQ
  have h4 : Nat.card (stabilizer E x) ≤ 18 := Nat.le_of_dvd (by norm_num) h3
  generalize Nat.card (stabilizer E x) = d at *
  generalize (orb E x).card = c at *
  interval_cases d <;> omega

/-- `M ∖ {Q}` is the union of two disjoint orbits of length `9`. -/
lemma decomposition : ∃ x1 x2 : X, x1 ∈ S.M.erase S.Q ∧ x2 ∈ S.M.erase S.Q ∧
    S.M.erase S.Q = orb E x1 ∪ orb E x2 ∧ Disjoint (orb E x1) (orb E x2) := by
  obtain ⟨x1, hx1⟩ : (S.M.erase S.Q).Nonempty := by
    rw [← card_pos, S.card_erase]; norm_num
  have hxQ1 := ne_of_mem_erase hx1
  have hxM1 := mem_of_mem_erase hx1
  have hc1 := (S.stab_orb hxM1 hxQ1).2
  obtain ⟨x2, hx2, hx2n⟩ : ∃ x2 ∈ S.M.erase S.Q, x2 ∉ orb E x1 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have := card_le_card (show S.M.erase S.Q ⊆ orb E x1 from h)
    rw [S.card_erase, hc1] at this
    omega
  have hc2 := (S.stab_orb (mem_of_mem_erase hx2) (ne_of_mem_erase hx2)).2
  have hdisj : Disjoint (orb E x1) (orb E x2) := by
    rw [disjoint_left]
    intro y hy1 hy2
    obtain ⟨g, rfl⟩ := mem_orb.mp hy1
    obtain ⟨h, hh⟩ := mem_orb.mp hy2
    exact hx2n (mem_orb.mpr ⟨h⁻¹ * g, by rw [mul_smul, ← hh, inv_smul_smul]⟩)
  refine ⟨x1, x2, hx1, hx2, ?_, hdisj⟩
  symm
  apply eq_of_subset_of_card_le
  · exact union_subset (S.orb_subset hxM1 hxQ1)
      (S.orb_subset (mem_of_mem_erase hx2) (ne_of_mem_erase hx2))
  · rw [card_union_of_disjoint hdisj, hc1, hc2, S.card_erase]

section Main

variable {S} {x1 x2 : X} (hx1 : x1 ∈ S.M.erase S.Q) (hx2 : x2 ∈ S.M.erase S.Q)
  (hdec : S.M.erase S.Q = orb E x1 ∪ orb E x2)

include hdec in
lemma fixes_M_of_fixes_both {g : E} (h1 : g • x1 = x1) (h2 : g • x2 = x2) :
    ∀ y ∈ S.M, g • y = y := by
  intro y hy
  by_cases hyQ : y = S.Q
  · rw [hyQ]; exact S.Q_fixed g
  have : y ∈ orb E x1 ∪ orb E x2 := by rw [← hdec]; exact mem_erase.mpr ⟨hyQ, hy⟩
  rcases mem_union.mp this with h | h
  · exact fixed_of_mem_orb h1 h
  · exact fixed_of_mem_orb h2 h

include hx1 hdec in
lemma Q_not_mem_orb : S.Q ∉ orb E x1 := by
  intro h
  have : S.Q ∈ S.M.erase S.Q := by rw [hdec]; exact mem_union_left _ h
  simp at this

include hx1 hdec in
/-- An element of order `3` fixing `x₁` fixes `M` pointwise; otherwise it would fix exactly
`{Q} ∪ O₁`, i.e. `10` points, contrary to Lemma `coll`. -/
lemma fixes_M_of_order3 {g : E} (hg : orderOf g = 3) (hgx : g • x1 = x1) :
    ∀ y ∈ S.M, g • y = y := by
  by_cases hx2' : g • x2 = x2
  · exact fixes_M_of_fixes_both hdec hgx hx2'
  exfalso
  have hsub := S.flag g hg S.Q S.hQ x1 (mem_of_mem_erase hx1) (ne_of_mem_erase hx1).symm
    (S.Q_fixed g) hgx
  have heq : fix X g = insert S.Q (orb E x1) := by
    ext y
    rw [mem_insert, mem_fix]
    constructor
    · intro hy
      by_cases hyQ : y = S.Q
      · exact Or.inl hyQ
      right
      have hyM := hsub (mem_fix.mpr hy)
      have : y ∈ orb E x1 ∪ orb E x2 := by rw [← hdec]; exact mem_erase.mpr ⟨hyQ, hyM⟩
      rcases mem_union.mp this with h | h
      · exact h
      · exact absurd (fixed_of_fixed_mem_orb h hy) hx2'
    · rintro (rfl | h)
      · exact S.Q_fixed g
      · exact fixed_of_mem_orb hgx h
  have hc1 := (S.stab_orb (mem_of_mem_erase hx1) (ne_of_mem_erase hx1)).2
  have hc : (fix X g).card = 10 := by
    rw [heq, card_insert_of_notMem (Q_not_mem_orb hx1 hdec), hc1]
  rcases S.coll g hg with h | h | h | h <;> omega

include hx1 hdec in
lemma fix_eq_M {g : E} (hg : orderOf g = 3) (hgx : g • x1 = x1) : fix X g = S.M := by
  apply Subset.antisymm
  · exact S.flag g hg S.Q S.hQ x1 (mem_of_mem_erase hx1) (ne_of_mem_erase hx1).symm
      (S.Q_fixed g) hgx
  · intro y hy
    exact mem_fix.mpr (fixes_M_of_order3 hx1 hdec hg hgx y hy)

/-- An element of order `9` does not fix `M` pointwise. -/
lemma not_kernel {a : E} (ha : orderOf a = 9) : ¬ ∀ y ∈ S.M, a • y = y := by
  intro hM
  have hsub : (range 9).image (fun i => a ^ i) ⊆ univ.filter fun g : E => ∀ x ∈ S.M, g • x = x := by
    intro g hg
    obtain ⟨i, -, rfl⟩ := mem_image.mp hg
    exact mem_filter.mpr ⟨mem_univ _, fun y hy => pow_fixed (hM y hy) i⟩
  have hinj : Set.InjOn (fun i => a ^ i) ↑(range 9) := by
    rw [coe_range, ← ha]; exact pow_injOn_Iio_orderOf
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  have := S.kernel
  omega

include hx1 hx2 hdec in
/-- `A₁ = E_{x₁}` contains an element of order `9` (it is cyclic), and such an element does not
fix `x₂`. -/
lemma exists_order_nine : ∃ a : E, orderOf a = 9 ∧ a • x1 = x1 ∧ a • x2 ≠ x2 := by
  have hst := (S.stab_orb (mem_of_mem_erase hx1) (ne_of_mem_erase hx1)).1
  obtain ⟨a, ha, hax⟩ : ∃ a : E, orderOf a = 9 ∧ a • x1 = x1 := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hsub : (univ.filter fun g : E => g • x1 = x1) ⊆
        univ.filter fun g : E => ∀ x ∈ S.M, g • x = x := by
      intro g hg
      have hg' := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_cases h1 : g = 1
      · subst h1; intro y _; exact one_smul E y
      have hdvd : orderOf g ∣ 9 := by
        have := orderOf_dvd_natCard (⟨g, mem_stabilizer_iff.mpr hg'⟩ : stabilizer E x1)
        rwa [Subgroup.orderOf_mk, hst] at this
      have hne1 : orderOf g ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
      have hle : orderOf g ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd
      have h3 : orderOf g = 3 := by
        have hne9 : orderOf g ≠ 9 := fun h => hno g h hg'
        interval_cases h : orderOf g <;> first | rfl | omega
      exact fixes_M_of_order3 hx1 hdec h3 hg'
    have := card_le_card hsub
    rw [card_stab_eq, hst] at this
    have := S.kernel
    omega
  refine ⟨a, ha, hax, fun hax2 => S.not_kernel ha (fixes_M_of_fixes_both hdec hax hax2)⟩

end Main

/-! ## The orbit count of `⟨a⟩` -/

/-- The condition of Lemma `par9` on an orbit `ω` of `⟨a⟩`: its stabilizer lies in `⟨a³⟩`. -/
def ParCond (a : E) (x : X) : Prop := ∀ k : ℤ, a ^ k • x = x → a ^ k ∈ Subgroup.zpowers (a ^ 3)

/-- For `a` of order `9`, the stabilizer of `x` in `⟨a⟩` lies in `⟨a³⟩` iff `a` moves `x`. -/
lemma parCond_iff {a : E} (ha : orderOf a = 9) (x : X) : ParCond a x ↔ a • x ≠ x := by
  have hmod : ∀ m n : ℤ, a ^ m = a ^ n ↔ m % 9 = n % 9 := fun m n => by
    rw [zpow_eq_zpow_iff_modEq, ha]; rfl
  constructor
  · intro h hax
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (h 1 (by simpa using hax))
    have h3j : a ^ ((3 : ℤ) * j) = a ^ (1 : ℤ) := by
      rw [zpow_mul, ← hj]; norm_cast
    have := (hmod _ _).mp h3j
    omega
  · intro hax k hk
    by_cases h3 : (3 : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := h3
      exact Subgroup.mem_zpowers_iff.mpr ⟨j, by rw [← zpow_natCast, ← zpow_mul]; rfl⟩
    exfalso
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (k * m) % 9 = 1 := by
      have : k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
      rcases this with h | h | h | h | h | h
      exacts [⟨1, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
        ⟨8, by omega⟩]
    have hst : a ^ k ∈ stabilizer E x := mem_stabilizer_iff.mpr hk
    have := Subgroup.zpow_mem _ hst m
    rw [← zpow_mul, show a ^ (k * m) = a ^ (1 : ℤ) from (hmod _ _).mpr (by omega), zpow_one]
      at this
    exact hax (mem_stabilizer_iff.mp this)

include S in
/-- **The orbit count in Theorem `noab81`.**  There is `a ∈ E` of order `9` such that exactly
`39` point orbits of `⟨a⟩` have stabilizer contained in `⟨a³⟩`. -/
theorem exists_count : ∃ a : E, orderOf a = 9 ∧
    Nat.card {ω : orbitRel.Quotient (Subgroup.zpowers a) X // ParCond a ω.out} = 39 := by
  classical
  obtain ⟨x1, x2, hx1, hx2, hdec, -⟩ := S.decomposition
  obtain ⟨a, ha, hax1, hax2⟩ := exists_order_nine hx1 hx2 hdec
  refine ⟨a, ha, ?_⟩
  have hc1 := (S.stab_orb (mem_of_mem_erase hx1) (ne_of_mem_erase hx1)).2
  have hpow : ∀ n : ℕ, n % 9 = 1 → a ^ n = a := fun n hn => by
    rw [← pow_mod_orderOf, ha, hn, pow_one]
  have hord : ∀ k : ℕ, k = 3 ∨ k = 6 → orderOf (a ^ k) = 3 := by
    rintro k (rfl | rfl) <;> rw [orderOf_pow' a (by norm_num), ha] <;> norm_num
  -- fixed sets
  have hfixM : ∀ k : ℕ, k = 3 ∨ k = 6 → fix X (a ^ k) = S.M := fun k hk =>
    fix_eq_M hx1 hdec (hord k hk) (pow_fixed hax1 k)
  have hfixa : fix X a = insert S.Q (orb E x1) := by
    ext y
    rw [mem_insert]
    constructor
    · intro hy
      by_cases hyQ : y = S.Q
      · exact Or.inl hyQ
      right
      have hyM : y ∈ S.M := by rw [← hfixM 3 (Or.inl rfl)]; exact fix_subset_fix_pow a 3 hy
      have : y ∈ orb E x1 ∪ orb E x2 := by rw [← hdec]; exact mem_erase.mpr ⟨hyQ, hyM⟩
      rcases mem_union.mp this with h | h
      · exact h
      · exact absurd (fixed_of_fixed_mem_orb h (mem_fix.mp hy)) hax2
    · rintro (rfl | h)
      · exact mem_fix.mpr (S.Q_fixed a)
      · exact mem_fix.mpr (fixed_of_mem_orb hax1 h)
  have hcard_a : (fix X a).card = 10 := by
    rw [hfixa, card_insert_of_notMem (Q_not_mem_orb hx1 hdec), hc1]
  have hfixu : ∀ k m : ℕ, (k * m) % 9 = 1 → fix X (a ^ k) = fix X a := fun k m h => by
    apply Subset.antisymm
    · have := fix_subset_fix_pow (X := X) (a ^ k) m
      rwa [← pow_mul, hpow _ h] at this
    · exact fix_subset_fix_pow a k
  have hval : ∀ i < 9, (fix X (a ^ i)).card =
      if i = 0 then 343 else if i % 3 = 0 then 19 else 10 := by
    intro i hi
    interval_cases i
    · simp [fix, S.card_X]
    · simp [hcard_a]
    · rw [hfixu 2 5 (by norm_num), hcard_a]; rfl
    · rw [hfixM 3 (Or.inl rfl), S.card_M]; rfl
    · rw [hfixu 4 7 (by norm_num), hcard_a]; rfl
    · rw [hfixu 5 2 (by norm_num), hcard_a]; rfl
    · rw [hfixM 6 (Or.inr rfl), S.card_M]; rfl
    · rw [hfixu 7 4 (by norm_num), hcard_a]; rfl
    · rw [hfixu 8 8 (by norm_num), hcard_a]; rfl
  -- Burnside
  have hfin : IsOfFinOrder a := orderOf_pos_iff.mp (by omega)
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Subgroup.zpowers a) X
  simp only [Fintype.card_eq_nat_card, natCard_fixedBy, Nat.card_zpowers, ha] at hB
  rw [← (finEquivZPowers hfin).sum_comp] at hB
  simp only [finEquivZPowers_apply] at hB
  rw [Fin.sum_univ_eq_sum_range (fun i => (fix X (a ^ i)).card), ha,
    Finset.sum_congr rfl (fun i hi => hval i (mem_range.mp hi))] at hB
  norm_num [Finset.sum_range_succ] at hB
  rw [Fintype.card_eq_nat_card] at hB
  -- `hB : 441 = card Ω * 9`
  have hB' : 441 = Nat.card (orbitRel.Quotient (Subgroup.zpowers a) X) * 9 := hB
  have hΩ : Nat.card (orbitRel.Quotient (Subgroup.zpowers a) X) = 49 := by omega
  -- orbits fixed by `a` correspond to fixed points of `a`
  have hzs : ∀ x : X, a • x = x → ∀ g : Subgroup.zpowers a, g • x = x := fun x hx g => by
    have : Subgroup.zpowers a ≤ stabilizer E x :=
      Subgroup.zpowers_le.mpr (mem_stabilizer_iff.mpr hx)
    exact mem_stabilizer_iff.mp (this g.2)
  have hout : ∀ x : X, a • x = x →
      (Quotient.mk'' x : orbitRel.Quotient (Subgroup.zpowers a) X).out = x := fun x hx => by
    have h := Quotient.mk_out' (s₁ := orbitRel (Subgroup.zpowers a) X) x
    rw [orbitRel_apply] at h
    obtain ⟨g, hg⟩ := h
    rw [← hg]; exact hzs x hx g
  have hfixcount : Nat.card {ω : orbitRel.Quotient (Subgroup.zpowers a) X //
      a • ω.out = ω.out} = 10 := by
    rw [← hcard_a, ← Nat.card_eq_finsetCard]
    symm
    refine Nat.card_congr
      { toFun := fun x => ⟨Quotient.mk'' x.1, by rw [hout x.1 (mem_fix.mp x.2)]; exact mem_fix.mp x.2⟩
        invFun := fun ω => ⟨ω.1.out, mem_fix.mpr ω.2⟩
        left_inv := fun x => Subtype.ext (hout x.1 (mem_fix.mp x.2))
        right_inv := fun ω => Subtype.ext (Quotient.out_eq' ω.1) }
  have hsplit := Nat.card_congr (Equiv.sumCompl
    (fun ω : orbitRel.Quotient (Subgroup.zpowers a) X => a • ω.out = ω.out))
  rw [Nat.card_sum, hΩ, hfixcount] at hsplit
  have hs : Nat.card {ω : orbitRel.Quotient (Subgroup.zpowers a) X // ParCond a ω.out}
      = Nat.card {ω : orbitRel.Quotient (Subgroup.zpowers a) X // ¬ a • ω.out = ω.out} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun ω => parCond_iff ha ω.out)
  omega

include S in
/-- **Theorem `noab81`, given Lemma `par9`.**  If for every `a` of order `9` the number of
point orbits of `⟨a⟩` with stabilizer in `⟨a³⟩` is even (Lemma `par9` with `e = 2`), the
setting is contradictory. -/
theorem false_of_par9 (hpar9 : ∀ a : E, orderOf a = 9 →
    Even (Nat.card {ω : orbitRel.Quotient (Subgroup.zpowers a) X // ParCond a ω.out})) :
    False := by
  obtain ⟨a, ha, hs⟩ := S.exists_count
  have := hpar9 a ha
  rw [hs] at this
  exact (by decide : ¬ Even 39) this

open NumberField Matrix IsCyclotomicExtension.Rat in
include S in
/-- **Theorem `noab81` with the algebraic core of Lemma `par9`.**  Assume (the representation
theoretic step of Lemma `par9` and Dembowski's orbit equality) that for every `a` of order `9`,
with `s` the number of orbits in `par9`, there are an `s × s` matrix `C` over `ℤ[ω] = 𝓞 K`
and diagonal matrices `D_P`, `D_L` with positive entries and equal determinant such that
`σ(C)ᵀ D_L C = 18 D_P`.  Then the setting is contradictory. -/
theorem false_of_gram (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (σ : Gal(K/ℚ)) (hσ : galEquivZMod 3 K σ = -1)
    (hgram : ∀ a : E, orderOf a = 9 →
      let s := Nat.card {ω : orbitRel.Quotient (Subgroup.zpowers a) X // ParCond a ω.out}
      ∃ (C : Matrix (Fin s) (Fin s) (𝓞 K)) (dP dL : Fin s → ℕ), (∀ i, dP i ≠ 0) ∧
        ∏ i, dP i = ∏ i, dL i ∧
        (C.map (RingOfIntegers.mapRingHom (σ : K →+* K)))ᵀ * diagonal (fun i => (dL i : 𝓞 K)) * C
          = (18 : 𝓞 K) • diagonal (fun i => (dP i : 𝓞 K))) :
    False := by
  refine S.false_of_par9 fun a ha => ?_
  obtain ⟨C, dP, dL, hdP, hd, hC⟩ := hgram a ha
  exact Par9.even_of_gram K σ hσ _ C dP dL hdP hd hC

end Setting

end NoAb81

end Plane18
