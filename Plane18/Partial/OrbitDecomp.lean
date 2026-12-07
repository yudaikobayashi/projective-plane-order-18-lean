import Plane18.Reps
import Plane18.Partial.Invariant

/-!
# Orbits of a collineation of prime order and the orbit (tactical) decomposition

A reusable framework for Section 10 of `paper/main.tex` (`sec:partial`, the matrix `K`).

Generic part, for a permutation `g` of a finite type with `g ^ p = 1`:

* `orb g z`: the orbit `{g^k z}` as a `Finset`; orbits are equal or disjoint (`orb_eq_of_mem`);
  `orb_card_fixed` / `orb_card_moved`: the orbit has `1` point if `z` is fixed and `p` points
  otherwise (`p` prime).
* `orbits g`: the set of orbits; `sum_orbits_card_filter` and `sum_orbits_sum`: summing over the
  orbits partitions any finset.

For a collineation `σ` (point permutation `σ.toP`, line permutation `σ.toL`):

* `meet_const_on_orb`: for a `σ`-invariant point set `O`, `|O ∩ m|` is constant on a line orbit;
  dually `through_const_on_orb`: the number of lines of an invariant line set `M` through `x` is
  constant on a point orbit.  So the orbit-matrix entries `pl.orbK O M = |O ∩ m|` (`m ∈ M`) and
  `orbK' M O = #{m ∈ M : x ∈ m}` (`x ∈ O`) are well defined (`orbK_eq`, `orbK'_eq`).
* `card_mul_orbK`: `|M| · pl.orbK O M = |O| · orbK' M O`; for two orbits of length `p` the two
  entries agree (`orbK_eq_orbK'`).
* Row and column sums: `sum_orbits_meet` (`∑_O |O ∩ m| = n + 1`) and `sum_orbits_through`
  (`∑_M #{m ∈ M : x ∈ m} = n + 1`); over the orbits of length `≠ 1` only:
  `sum_long_orbits_meet` (`n + 1 − #(fixed points on m)`) and `sum_long_orbits_through`.
  For `σ` of order `19` with `Fix(σ) = (P, ℓ)` and `m ∈ L_j` this is `∑_k K_kj + |ℓ ∩ m| = 19`,
  i.e. the paper's `∑_k K_kj = 18`.
* Gram identity: `sum_orbits_through_mul_orbK`:
  `∑_M #{m ∈ M : x ∈ m} · pl.orbK O' M = |O'| + n · [x ∈ O']` for an invariant point set `O'`
  (the identity behind `K Kᵀ = 18 (I + J)`).

Application (Proposition `nosub19`, second part, now without assuming the entries are given):

* `orbit_meet_le_four`: for a collineation with `σ^19 = 1` of a plane of order `18`, a point orbit
  `O` and a line orbit `M` of length `19`, every line of `M` meets `O` in at most `4` points
  (`K_kj ≤ 4`).
-/

open Finset Equiv
open scoped Classical

namespace Plane18

section orbits

variable {α : Type*} [Fintype α] (g : Equiv.Perm α)

/-- The orbit `{g^k z : k ∈ ℕ}` of `z`. -/
noncomputable def orb (z : α) : Finset α := univ.filter fun w => ∃ k : ℕ, (g ^ k) z = w

/-- The set of all orbits. -/
noncomputable def orbits : Finset (Finset α) := univ.image (orb g)

variable {g}

lemma mem_orb {z w : α} : w ∈ orb g z ↔ ∃ k : ℕ, (g ^ k) z = w := by simp [orb]

lemma mem_orb_self (z : α) : z ∈ orb g z := mem_orb.mpr ⟨0, by simp⟩

lemma pow_apply_mem_orb {z w : α} (hw : w ∈ orb g z) (m : ℕ) : (g ^ m) w ∈ orb g z := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hw
  exact mem_orb.mpr ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply]⟩

lemma apply_mem_orb {z w : α} (hw : w ∈ orb g z) : g w ∈ orb g z := by
  simpa using pow_apply_mem_orb hw 1

lemma orb_mem_orbits (z : α) : orb g z ∈ orbits g := Finset.mem_image_of_mem _ (mem_univ z)

variable {p : ℕ} (hg : g ^ p = 1)
include hg

lemma mem_orb_symm (hp : 0 < p) {z w : α} (hw : w ∈ orb g z) : z ∈ orb g w := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hw
  refine mem_orb.mpr ⟨k * (p - 1), ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add]
  have : k * (p - 1) + k = p * k := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [this, pow_mul, hg, one_pow]; rfl

lemma orb_eq_of_mem (hp : 0 < p) {z w : α} (hw : w ∈ orb g z) : orb g w = orb g z := by
  have sub : ∀ {a b : α}, b ∈ orb g a → orb g b ⊆ orb g a := by
    intro a b hb u hu
    obtain ⟨k, rfl⟩ := mem_orb.mp hu
    exact pow_apply_mem_orb hb k
  exact Finset.Subset.antisymm (sub hw) (sub (mem_orb_symm hg hp hw))

lemma mem_orbit_iff (hp : 0 < p) {O : Finset α} (hO : O ∈ orbits g) (x : α) :
    x ∈ O ↔ orb g x = O := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hO
  exact ⟨orb_eq_of_mem hg hp, fun h => h ▸ mem_orb_self x⟩

/-- Summing over the orbits partitions a finset. -/
lemma sum_orbits_sum (hp : 0 < p) {β : Type*} [AddCommMonoid β] (S : Finset α) (F : α → β) :
    ∑ O ∈ orbits g, ∑ y ∈ S.filter (· ∈ O), F y = ∑ y ∈ S, F y := by
  have h := Finset.sum_fiberwise_of_maps_to (s := S) (t := orbits g) (g := orb g)
    (fun y _ => orb_mem_orbits y) F
  rw [← h]
  refine Finset.sum_congr rfl fun O hO => ?_
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  exact mem_orbit_iff hg hp hO x

lemma sum_orbits_card_filter (hp : 0 < p) (S : Finset α) :
    ∑ O ∈ orbits g, (S.filter (· ∈ O)).card = S.card := by
  have := sum_orbits_sum hg hp S (fun _ => (1 : ℕ))
  simpa using this

omit hg in
lemma orb_card_fixed {z : α} (hz : g z = z) : (orb g z).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨z, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_orb_self z, fun w hw => ?_⟩⟩
  obtain ⟨k, rfl⟩ := mem_orb.mp hw
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hz k

/-- A non-fixed point has an orbit of length `p`. -/
lemma orb_card_moved [hp : Fact p.Prime] {z : α} (hz : g z ≠ z) : (orb g z).card = p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have himg : (univ : Finset (ZMod p)).image (fun k => zact g k z) = orb g z := by
    ext w
    simp only [Finset.mem_image, mem_univ, true_and, mem_orb]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.val, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ZMod p), ?_⟩
      simp only [zact, ZMod.val_natCast]
      rw [pow_mod_eq_of_pow_eq_one hg]
  rw [← himg, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro a b hab
  have hab' : zact g a z = zact g b z := hab
  have h0 : zact g (-b + a) z = z := by
    rw [zact_add g hg, Equiv.Perm.mul_apply, hab', ← Equiv.Perm.mul_apply, ← zact_add g hg,
      neg_add_cancel, zact_zero]; rfl
  have := zact_free g p hg hz h0
  linear_combination this

/-- Only the moved elements of `S` lie in orbits of length `≠ 1`. -/
lemma sum_long_orbits_card_filter (hp : 0 < p) (S : Finset α) :
    ∑ O ∈ (orbits g).filter (fun O => O.card ≠ 1), (S.filter (· ∈ O)).card
      = (S.filter fun y => g y ≠ y).card := by
  rw [← sum_orbits_card_filter hg hp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun O hO => ?_
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hO
  split_ifs with h
  · rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    constructor
    · intro hy
      refine ⟨fun hfix => h ?_, hy⟩
      rw [← orb_eq_of_mem hg hp hy]
      exact orb_card_fixed hfix
    · exact fun hy => hy.2
  · push Not at h
    rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyO
    simp only [Finset.mem_filter] at hy
    exact hy.2 (Finset.card_le_one.mp h.le _ (apply_mem_orb hyO) _ hyO)

end orbits

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n)

/-- The number of lines of `M` through `x`. -/
noncomputable def through (M : Finset L) (x : P) : ℕ := (M.filter fun ℓ => pl.inc x ℓ).card

/-- Orbit-matrix entry `|O ∩ m|` for `m ∈ M` (well defined by `orbK_eq`). -/
noncomputable def orbK (O : Finset P) (M : Finset L) : ℕ := (∑ ℓ ∈ M, pl.meet O ℓ) / M.card

/-- Dual orbit-matrix entry `#{m ∈ M : x ∈ m}` for `x ∈ O` (well defined by `orbK'_eq`). -/
noncomputable def orbK' (M : Finset L) (O : Finset P) : ℕ := (∑ x ∈ O, pl.through M x) / O.card

end ProjectivePlane

namespace Collineation

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
  (σ : Collineation pl)

lemma meet_toL (O : Finset P) (hO : ∀ x ∈ O, σ.toP x ∈ O) (ℓ : L) :
    pl.meet O (σ.toL ℓ) = pl.meet O ℓ := by
  have himg : (O.filter fun x => pl.inc x ℓ).image σ.toP = O.filter fun x => pl.inc x (σ.toL ℓ) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxO, hxl⟩, rfl⟩
      exact ⟨hO x hxO, (σ.inc_iff x ℓ).mpr hxl⟩
    · rintro ⟨hyO, hyl⟩
      refine ⟨σ.toP.symm y, ⟨?_, ?_⟩, by simp⟩
      · rw [← σ.mem_iff_of_invariant O hO]; simpa using hyO
      · rw [← σ.inc_iff]; simpa using hyl
  rw [ProjectivePlane.meet, ProjectivePlane.meet, ← himg,
    Finset.card_image_of_injective _ σ.toP.injective]

lemma through_toP (M : Finset L) (hM : ∀ ℓ ∈ M, σ.toL ℓ ∈ M) (x : P) :
    pl.through M (σ.toP x) = pl.through M x := by
  have hMiff : ∀ ℓ, σ.toL ℓ ∈ M ↔ ℓ ∈ M := by
    intro ℓ
    have himg : M.image σ.toL = M :=
      Finset.eq_of_subset_of_card_le (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hM z hz)
        (by rw [Finset.card_image_of_injective _ σ.toL.injective])
    constructor
    · intro h
      rw [← himg] at h
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp h
      rwa [← σ.toL.injective hzx]
    · exact hM ℓ
  have himg : (M.filter fun ℓ => pl.inc x ℓ).image σ.toL = M.filter fun ℓ => pl.inc (σ.toP x) ℓ := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨ℓ, ⟨hM', hxl⟩, rfl⟩
      exact ⟨hM ℓ hM', (σ.inc_iff x ℓ).mpr hxl⟩
    · rintro ⟨hm, hxm⟩
      refine ⟨σ.toL.symm m, ⟨?_, ?_⟩, by simp⟩
      · rw [← hMiff]; simpa using hm
      · rw [← σ.inc_iff]; simpa using hxm
  rw [ProjectivePlane.through, ProjectivePlane.through, ← himg, Finset.card_image_of_injective _ σ.toL.injective]

/-- `|O ∩ m|` is constant on a line orbit, for an invariant point set `O`. -/
lemma meet_const_on_orb (O : Finset P) (hO : ∀ x ∈ O, σ.toP x ∈ O) {ℓ m : L}
    (hm : m ∈ orb σ.toL ℓ) : pl.meet O m = pl.meet O ℓ := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, σ.meet_toL O hO]
    exact ih (pow_apply_mem_orb (mem_orb_self ℓ) k)

/-- The number of lines of an invariant line set through `x` is constant on a point orbit. -/
lemma through_const_on_orb (M : Finset L) (hM : ∀ ℓ ∈ M, σ.toL ℓ ∈ M) {x y : P}
    (hy : y ∈ orb σ.toP x) : pl.through M y = pl.through M x := by
  obtain ⟨k, rfl⟩ := mem_orb.mp hy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, σ.through_toP M hM]
    exact ih (pow_apply_mem_orb (mem_orb_self x) k)

lemma orb_invariant_P (x : P) : ∀ y ∈ orb σ.toP x, σ.toP y ∈ orb σ.toP x :=
  fun _ hy => apply_mem_orb hy

lemma orb_invariant_L (ℓ : L) : ∀ m ∈ orb σ.toL ℓ, σ.toL m ∈ orb σ.toL ℓ :=
  fun _ hm => apply_mem_orb hm

/-- Double counting of incidences between `O` and `M`. -/
lemma sum_meet_eq_sum_through (O : Finset P) (M : Finset L) :
    ∑ ℓ ∈ M, pl.meet O ℓ = ∑ x ∈ O, pl.through M x :=
  (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := O) (t := M)
    (fun x ℓ => pl.inc x ℓ)).symm

variable {σ}
variable {p : ℕ} (hσP : σ.toP ^ p = 1) (hσL : σ.toL ^ p = 1)

/-- The orbit-matrix entry is well defined: `pl.orbK O M = |O ∩ m|` for every `m ∈ M`. -/
lemma orbK_eq (O : Finset P) (hO : ∀ x ∈ O, σ.toP x ∈ O) (ℓ : L) {m : L}
    (hm : m ∈ orb σ.toL ℓ) : pl.orbK O (orb σ.toL ℓ) = pl.meet O m := by
  have hc : ∀ m' ∈ orb σ.toL ℓ, pl.meet O m' = pl.meet O ℓ :=
    fun m' hm' => σ.meet_const_on_orb O hO hm'
  rw [ProjectivePlane.orbK, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hc m hm,
    Nat.mul_div_cancel_left _ (Finset.card_pos.mpr ⟨ℓ, mem_orb_self ℓ⟩)]

lemma orbK'_eq (M : Finset L) (hM : ∀ ℓ ∈ M, σ.toL ℓ ∈ M) (x : P) {y : P}
    (hy : y ∈ orb σ.toP x) : pl.orbK' M (orb σ.toP x) = pl.through M y := by
  have hc : ∀ y' ∈ orb σ.toP x, pl.through M y' = pl.through M x :=
    fun y' hy' => σ.through_const_on_orb M hM hy'
  rw [ProjectivePlane.orbK', Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hc y hy,
    Nat.mul_div_cancel_left _ (Finset.card_pos.mpr ⟨x, mem_orb_self x⟩)]

/-- `|M| · K(O, M) = |O| · K'(M, O)` for a point orbit `O` and a line orbit `M`. -/
lemma card_mul_orbK (x : P) (ℓ : L) :
    (orb σ.toL ℓ).card * pl.orbK (orb σ.toP x) (orb σ.toL ℓ)
      = (orb σ.toP x).card * pl.orbK' (orb σ.toL ℓ) (orb σ.toP x) := by
  have h := sum_meet_eq_sum_through (pl := pl) (orb σ.toP x) (orb σ.toL ℓ)
  rw [Finset.sum_congr rfl fun m hm =>
      (orbK_eq (O := orb σ.toP x) (σ.orb_invariant_P x) ℓ hm).symm,
    Finset.sum_congr rfl fun y hy =>
      (orbK'_eq (M := orb σ.toL ℓ) (σ.orb_invariant_L ℓ) x hy).symm] at h
  simpa [Finset.sum_const, smul_eq_mul] using h

/-- For two orbits of the same length, `K(O, M) = K'(M, O)`. -/
lemma orbK_eq_orbK' (x : P) (ℓ : L) (hc : (orb σ.toP x).card = (orb σ.toL ℓ).card) :
    pl.orbK (orb σ.toP x) (orb σ.toL ℓ) = pl.orbK' (orb σ.toL ℓ) (orb σ.toP x) := by
  have h := card_mul_orbK (σ := σ) x ℓ
  rw [hc] at h
  exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr ⟨ℓ, mem_orb_self ℓ⟩) h

include hσP in
/-- Column sum: a line meets the point orbits in `n + 1` points altogether. -/
theorem sum_orbits_meet (hp : 0 < p) (m : L) : ∑ O ∈ orbits σ.toP, pl.meet O m = n + 1 := by
  rw [← pl.card_on_line m, ← sum_orbits_card_filter hσP hp]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [ProjectivePlane.meet, Finset.filter_filter]
  congr 1; ext x; simp [and_comm]

include hσL in
/-- Row sum: the lines through a point lie in the line orbits, `n + 1` altogether. -/
theorem sum_orbits_through (hp : 0 < p) (x : P) :
    ∑ M ∈ orbits σ.toL, pl.through M x = n + 1 := by
  rw [← pl.card_through x, ← sum_orbits_card_filter hσL hp]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [ProjectivePlane.through, Finset.filter_filter]
  congr 1; ext ℓ; simp [and_comm]

include hσL in
/-- Gram identity: `∑_M #{m ∈ M : x ∈ m} · K(O', M) = |O'| + n·[x ∈ O']` for an invariant
point set `O'` (the identity behind `K Kᵀ = n I + (orbit lengths)`). -/
theorem sum_orbits_through_mul_orbK (hp : 0 < p) (O' : Finset P)
    (hO' : ∀ y ∈ O', σ.toP y ∈ O') (x : P) :
    ∑ M ∈ orbits σ.toL, pl.through M x * pl.orbK O' M = O'.card + if x ∈ O' then n else 0 := by
  rw [← pl.sum_meet_pencil O' x, ← sum_orbits_sum hσL hp]
  refine Finset.sum_congr rfl fun M hM => ?_
  obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp hM
  have : ∀ m ∈ (univ.filter fun m => pl.inc x m).filter (· ∈ orb σ.toL ℓ),
      pl.meet O' m = pl.orbK O' (orb σ.toL ℓ) := by
    intro m hm
    simp only [Finset.mem_filter] at hm
    exact (orbK_eq O' hO' ℓ hm.2).symm
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, ProjectivePlane.through, Finset.filter_filter]
  congr 2; ext m; simp [and_comm]

include hσP in
/-- Column sum over the orbits of length `≠ 1`: `n + 1 − #(fixed points on m)`. -/
theorem sum_long_orbits_meet (hp : 0 < p) (m : L) :
    ∑ O ∈ (orbits σ.toP).filter (fun O => O.card ≠ 1), pl.meet O m
      = ((univ.filter fun y => pl.inc y m).filter fun y => σ.toP y ≠ y).card := by
  rw [← sum_long_orbits_card_filter hσP hp]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [ProjectivePlane.meet, Finset.filter_filter]
  congr 1; ext x; simp [and_comm]

include hσL in
/-- Row sum over the line orbits of length `≠ 1`: `n + 1 − #(fixed lines through x)`. -/
theorem sum_long_orbits_through (hp : 0 < p) (x : P) :
    ∑ M ∈ (orbits σ.toL).filter (fun M => M.card ≠ 1), pl.through M x
      = ((univ.filter fun ℓ => pl.inc x ℓ).filter fun ℓ => σ.toL ℓ ≠ ℓ).card := by
  rw [← sum_long_orbits_card_filter hσL hp]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [ProjectivePlane.through, Finset.filter_filter]
  congr 1; ext ℓ; simp [and_comm]

end Collineation

namespace Collineation

variable {P L : Type*} [Fintype P] [Fintype L]

/-- **Proposition `nosub19`, second part, from the orbit structure.** For a collineation `σ` with
`σ^19 = 1` of a plane of order `18`, a point orbit `O = orb σ x` and a line orbit `M = orb σ ℓ` of
length `19` (`σ x ≠ x`, `σ ℓ ≠ ℓ`), every line of `M` meets `O` in at most `4` points. -/
theorem orbit_meet_le_four {pl : ProjectivePlane P L 18} (σ : Collineation pl)
    (hσP : σ.toP ^ 19 = 1) (hσL : σ.toL ^ 19 = 1) {x : P} (hx : σ.toP x ≠ x)
    {ℓ : L} (hℓ : σ.toL ℓ ≠ ℓ) {m : L} (hm : m ∈ orb σ.toL ℓ) :
    pl.meet (orb σ.toP x) m ≤ 4 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine pl.entry_le_four (orb σ.toP x) (orb σ.toL ℓ) (orb_card_moved hσP hx)
    (orb_card_moved hσL hℓ) (pl.meet (orb σ.toP x) m) fun m' hm' => ?_
  rw [σ.meet_const_on_orb _ (σ.orb_invariant_P x) hm',
    σ.meet_const_on_orb _ (σ.orb_invariant_P x) hm]

/-- The same bound for the orbit-matrix entry `K_kj = pl.orbK O_k L_j`. -/
theorem orbK_le_four {pl : ProjectivePlane P L 18} (σ : Collineation pl)
    (hσP : σ.toP ^ 19 = 1) (hσL : σ.toL ^ 19 = 1) {x : P} (hx : σ.toP x ≠ x)
    {ℓ : L} (hℓ : σ.toL ℓ ≠ ℓ) : pl.orbK (orb σ.toP x) (orb σ.toL ℓ) ≤ 4 := by
  rw [orbK_eq _ (σ.orb_invariant_P x) ℓ (mem_orb_self ℓ)]
  exact orbit_meet_le_four σ hσP hσL hx hℓ (mem_orb_self ℓ)

end Collineation

end Plane18
