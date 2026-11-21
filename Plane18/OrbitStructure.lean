import Plane18.Triangle
import Plane18.Reps

/-!
# Orbit structure for the triangle case (Lemma "Orbit structure" of the paper)

A packaged triangle: three fixed points `vtx k`, three fixed lines `side k` with
`vtx a ∈ side k ↔ a ≠ k`, and these are all the fixed points and lines.
-/

open Finset Equiv
open scoped Classical

namespace Plane18

variable {P L : Type*} [Fintype P] [Fintype L]

/-- The triangle of fixed points and fixed lines of a collineation. -/
structure Tri (pl : ProjectivePlane P L 18) (σ : Collineation pl) where
  vtx : Fin 3 → P
  side : Fin 3 → L
  vtx_inj : Function.Injective vtx
  side_inj : Function.Injective side
  vtx_fixed : ∀ a, σ.toP (vtx a) = vtx a
  side_fixed : ∀ k, σ.toL (side k) = side k
  inc_iff : ∀ a k, pl.inc (vtx a) (side k) ↔ a ≠ k
  fixedPts_eq : ∀ z, σ.toP z = z ↔ ∃ a, z = vtx a
  fixedLines_eq : ∀ ℓ, σ.toL ℓ = ℓ ↔ ∃ k, ℓ = side k

theorem nonempty_tri (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσP : σ.toP ^ 17 = 1) (hσL : σ.toL ^ 17 = 1) (hne : σ.toP ≠ 1) : Nonempty (Tri pl σ) := by
  obtain ⟨P0, P1, P2, L0, L1, L2, hF, h01, h02, h12, hncol, h1L0, h2L0, hn0, h0L1, h2L1, hn1,
    h0L2, h1L2, hn2, hFL, hL01, hL02, hL12⟩ := triangle_structure pl σ hσP hσL hne
  have hfix : ∀ x, x ∈ σ.fixedPts ↔ σ.toP x = x := by intro x; simp [Collineation.fixedPts]
  have hlfix : ∀ ℓ, ℓ ∈ σ.fixedLines ↔ σ.toL ℓ = ℓ := by intro ℓ; simp [Collineation.fixedLines]
  refine ⟨⟨![P0, P1, P2], ![L0, L1, L2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a
    rw [← hfix, hF]
    fin_cases a <;> simp
  · intro k
    rw [← hlfix, hFL]
    fin_cases k <;> simp
  · intro a k
    fin_cases a <;> fin_cases k <;> simp_all
  · intro z
    rw [← hfix, hF]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp
  · intro ℓ
    rw [← hlfix, hFL]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp

section generic

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [hp : Fact p.Prime]

lemma zact_mem {S : Finset α} (hS : ∀ z ∈ S, g z ∈ S) {z : α} (hz : z ∈ S) (k : ZMod p) :
    zact g k z ∈ S := by
  unfold zact
  have : ∀ m : ℕ, (g ^ m) z ∈ S := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hS _ ih
  exact this _

/-- An invariant set of `p` non-fixed points is a single orbit. -/
lemma single_orbit (hg : g ^ p = 1) {S : Finset α} (hS : ∀ z ∈ S, g z ∈ S)
    (hmoved : ∀ z ∈ S, g z ≠ z) (hcard : S.card = p) {s : α} (hs : s ∈ S) :
    ∀ z ∈ S, ∃! m : ZMod p, z = zact g m s := by
  have hinj : Function.Injective (fun m : ZMod p => zact g m s) := by
    intro m m' h
    simp only at h
    have h2 : zact g (-m' + m) s = s := by
      rw [zact_add g hg, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← zact_add g hg,
        neg_add_cancel, zact_zero]; rfl
    have := zact_free g p hg (hmoved s hs) h2
    linear_combination this
  have himg : (Finset.univ.image fun m : ZMod p => zact g m s) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨m, rfl⟩ := hz
      exact zact_mem g p hS hs m
    · rw [hcard, Finset.card_image_of_injective _ hinj]
      simp
  intro z hz
  rw [← himg] at hz
  simp only [Finset.mem_image, mem_univ, true_and] at hz
  obtain ⟨m, hm⟩ := hz
  exact ⟨m, hm.symm, fun m' hm' => hinj (hm'.symm.trans hm.symm)⟩

end generic

section repsOn

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [hp : Fact p.Prime]

lemma pow_mem_of_inv {S : Finset α} (hS : ∀ z ∈ S, g z ∈ S) {z : α} (hz : z ∈ S) (m : ℕ) :
    (g ^ m) z ∈ S := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hS _ ih

/-- Orbit representatives on an invariant set of non-fixed points. -/
theorem exists_reps_on (hg : g ^ p = 1) (S : Finset α) (hS : ∀ z ∈ S, g z ∈ S)
    (hmoved : ∀ z ∈ S, g z ≠ z) :
    ∃ (r : ℕ) (x : Fin r → α), r * p = S.card ∧ (∀ a, x a ∈ S) ∧
      ∀ z ∈ S, ∃! ak : Fin r × ZMod p, z = zact g ak.2 (x ak.1) := by
  classical
  have hiff : ∀ z, z ∈ S ↔ g z ∈ S := by
    intro z
    refine ⟨hS z, fun h => ?_⟩
    have := pow_mem_of_inv g hS h (p - 1)
    have h2 : (g ^ (p - 1)) (g z) = z := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, hg]; rfl
    rwa [h2] at this
  let g' : Equiv.Perm {z // z ∈ S} := g.subtypePerm (fun z => (hiff z).symm)
  have hg' : g' ^ p = 1 := by
    ext z
    have := congrArg (fun h : Equiv.Perm α => (h z : α)) hg
    simpa [g', Equiv.Perm.subtypePerm_pow] using this
  have hzact : ∀ (k : ZMod p) (y : {z // z ∈ S}), ((zact g' k y : {z // z ∈ S}) : α) = zact g k y := by
    intro k y
    simp [zact, g', Equiv.Perm.subtypePerm_pow]
  obtain ⟨r, ⟨R⟩⟩ := exists_reps g' p hg'
  have hcard := reps_card g' p hg' R
  have h0 : (Finset.univ.filter fun z : {z // z ∈ S} => g' z = z).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ h
    exact hmoved z.1 z.2 (by simpa [g'] using congrArg Subtype.val h)
  have hcard' : r * p = S.card := by
    have h1 : r * p + 0 = Fintype.card {z // z ∈ S} := by
      rw [← h0]
      convert hcard using 2
      congr
    rw [Fintype.card_coe] at h1
    omega
  refine ⟨r, fun a => (R.x a).1, hcard', fun a => (R.x a).2, ?_⟩
  intro z hz
  have hmv : g' ⟨z, hz⟩ ≠ ⟨z, hz⟩ := fun h => hmoved z hz (by simpa [g'] using congrArg Subtype.val h)
  obtain ⟨ak, hak, huniq⟩ := R.cover ⟨z, hz⟩ hmv
  refine ⟨ak, ?_, ?_⟩
  · have := congrArg Subtype.val hak
    rw [hzact] at this
    exact this
  · intro bl hbl
    apply huniq
    apply Subtype.ext
    rw [hzact]
    exact hbl

end repsOn

namespace Tri

variable {pl : ProjectivePlane P L 18} {σ : Collineation pl} (T : Tri pl σ)

/-- Non-vertex points of the side `k` (the paper's `S_k`). -/
noncomputable def sidePts (k : Fin 3) : Finset P :=
  univ.filter fun z => pl.inc z (T.side k) ∧ ∀ a, z ≠ T.vtx a

/-- Lines through the vertex `k` other than the sides (the paper's `V_k`). -/
noncomputable def vLines (k : Fin 3) : Finset L :=
  univ.filter fun m => pl.inc (T.vtx k) m ∧ ∀ j, m ≠ T.side j

lemma card_sidePts (k : Fin 3) : (T.sidePts k).card = 17 := by
  have h1 : (univ.filter fun z => pl.inc z (T.side k)).card = 19 := pl.card_on_line _
  have h2 : ((univ.filter fun z => pl.inc z (T.side k)).filter fun z => ∃ a, z = T.vtx a).card
      = 2 := by
    have : ((univ.filter fun z => pl.inc z (T.side k)).filter fun z => ∃ a, z = T.vtx a)
        = (univ.filter fun a : Fin 3 => a ≠ k).image T.vtx := by
      ext z
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hz, a, rfl⟩
        exact ⟨a, (T.inc_iff a k).mp hz, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(T.inc_iff a k).mpr ha, a, rfl⟩
    rw [this, Finset.card_image_of_injective _ T.vtx_inj]
    fin_cases k <;> decide
  have := Finset.card_filter_add_card_filter_not (s := univ.filter fun z => pl.inc z (T.side k))
    (fun z => ∃ a, z = T.vtx a)
  have hS : T.sidePts k = (univ.filter fun z => pl.inc z (T.side k)).filter
      (fun z => ¬ ∃ a, z = T.vtx a) := by
    ext z
    simp [sidePts]
  rw [hS]
  omega

lemma card_vLines (k : Fin 3) : (T.vLines k).card = 17 := by
  have h1 : (univ.filter fun m => pl.inc (T.vtx k) m).card = 19 := pl.card_through _
  have h2 : ((univ.filter fun m => pl.inc (T.vtx k) m).filter fun m => ∃ j, m = T.side j).card
      = 2 := by
    have : ((univ.filter fun m => pl.inc (T.vtx k) m).filter fun m => ∃ j, m = T.side j)
        = (univ.filter fun j : Fin 3 => j ≠ k).image T.side := by
      ext m
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hm, j, rfl⟩
        exact ⟨j, fun h => (T.inc_iff k j).mp hm h.symm, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨(T.inc_iff k j).mpr (Ne.symm hj), j, rfl⟩
    rw [this, Finset.card_image_of_injective _ T.side_inj]
    fin_cases k <;> decide
  have := Finset.card_filter_add_card_filter_not (s := univ.filter fun m => pl.inc (T.vtx k) m)
    (fun m => ∃ j, m = T.side j)
  have hV : T.vLines k = (univ.filter fun m => pl.inc (T.vtx k) m).filter
      (fun m => ¬ ∃ j, m = T.side j) := by
    ext m
    simp [vLines]
  rw [hV]
  omega

lemma sidePts_inv {k : Fin 3} {z : P} (hz : z ∈ T.sidePts k) : σ.toP z ∈ T.sidePts k := by
  simp only [sidePts, Finset.mem_filter, mem_univ, true_and] at hz ⊢
  refine ⟨?_, fun a h => hz.2 a ?_⟩
  · have := (σ.inc_iff z (T.side k)).mpr hz.1
    rwa [T.side_fixed] at this
  · apply σ.toP.injective
    rw [← h]
    rw [h, T.vtx_fixed]

lemma sidePts_moved {k : Fin 3} {z : P} (hz : z ∈ T.sidePts k) : σ.toP z ≠ z := by
  intro h
  obtain ⟨a, ha⟩ := (T.fixedPts_eq z).mp h
  simp only [sidePts, Finset.mem_filter, mem_univ, true_and] at hz
  exact hz.2 a ha

lemma vLines_inv {k : Fin 3} {m : L} (hm : m ∈ T.vLines k) : σ.toL m ∈ T.vLines k := by
  simp only [vLines, Finset.mem_filter, mem_univ, true_and] at hm ⊢
  refine ⟨?_, fun j h => hm.2 j ?_⟩
  · have := (σ.inc_iff (T.vtx k) m).mpr hm.1
    rwa [T.vtx_fixed] at this
  · apply σ.toL.injective
    rw [← h]
    rw [h, T.side_fixed]

lemma vLines_moved {k : Fin 3} {m : L} (hm : m ∈ T.vLines k) : σ.toL m ≠ m := by
  intro h
  obtain ⟨j, hj⟩ := (T.fixedLines_eq m).mp h
  simp only [vLines, Finset.mem_filter, mem_univ, true_and] at hm
  exact hm.2 j hj

theorem sidePts_cover (hσP : σ.toP ^ 17 = 1) (k : Fin 3) {s : P} (hs : s ∈ T.sidePts k) :
    ∀ z ∈ T.sidePts k, ∃! m : ZMod 17, z = zact σ.toP m s := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact single_orbit σ.toP 17 hσP (fun z hz => T.sidePts_inv hz)
    (fun z hz => T.sidePts_moved hz) (T.card_sidePts k) hs

theorem vLines_cover (hσL : σ.toL ^ 17 = 1) (k : Fin 3) {v : L} (hv : v ∈ T.vLines k) :
    ∀ m ∈ T.vLines k, ∃! w : ZMod 17, m = zact σ.toL w v := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact single_orbit σ.toL 17 hσL (fun m hm => T.vLines_inv hm)
    (fun m hm => T.vLines_moved hm) (T.card_vLines k) hv

/-- The point `v ∩ L_k` of a line `v ∈ V_k` lies in `S_k`. -/
lemma vLine_meets_side {k : Fin 3} {v : L} (hv : v ∈ T.vLines k) :
    ∃! z : P, z ∈ T.sidePts k ∧ pl.inc z v := by
  simp only [vLines, Finset.mem_filter, mem_univ, true_and] at hv
  obtain ⟨z, ⟨hzv, hzk⟩, huniq⟩ := pl.point_on v (T.side k) (hv.2 k)
  refine ⟨z, ⟨?_, hzv⟩, ?_⟩
  · simp only [sidePts, Finset.mem_filter, mem_univ, true_and]
    refine ⟨hzk, fun a h => ?_⟩
    -- `z = vtx a` lies on `v` and on `side k`, so `a ≠ k`, and `v` passes through `vtx k` and `vtx a`
    have hak : a ≠ k := fun h' => by
      have := (T.inc_iff a k).mp (h ▸ hzk)
      exact this h'
    have hne : T.vtx k ≠ T.vtx a := fun h' => hak (T.vtx_inj h').symm
    have hex : ∃ i : Fin 3, i ≠ k ∧ i ≠ a := by
      fin_cases k <;> fin_cases a <;> simp_all <;> decide
    obtain ⟨i, hik, hia⟩ := hex
    have hveq := line_eq_of_two_points pl hne hv.1 (h ▸ hzv)
      ((T.inc_iff k i).mpr (Ne.symm hik)) ((T.inc_iff a i).mpr (Ne.symm hia))
    exact hv.2 i hveq
  · rintro z' ⟨hz'S, hz'v⟩
    simp only [sidePts, Finset.mem_filter, mem_univ, true_and] at hz'S
    exact huniq z' ⟨hz'v, hz'S.1⟩

/-- `S_k` is one orbit of length `17` (paper, Lemma "Orbit structure" (a)). -/
theorem sidePts_orbit (hσP : σ.toP ^ 17 = 1) (k : Fin 3) :
    ∃ s ∈ T.sidePts k, ∀ z ∈ T.sidePts k, ∃! m : ZMod 17, z = zact σ.toP m s := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hne : (T.sidePts k).Nonempty := by
    rw [← Finset.card_pos, T.card_sidePts]; norm_num
  obtain ⟨s, hs⟩ := hne
  exact ⟨s, hs, single_orbit σ.toP 17 hσP (fun z hz => T.sidePts_inv hz)
    (fun z hz => T.sidePts_moved hz) (T.card_sidePts k) hs⟩

/-- `V_k` is one orbit of length `17` (paper, Lemma "Orbit structure" (b)). -/
theorem vLines_orbit (hσL : σ.toL ^ 17 = 1) (k : Fin 3) :
    ∃ v ∈ T.vLines k, ∀ m ∈ T.vLines k, ∃! w : ZMod 17, m = zact σ.toL w v := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hne : (T.vLines k).Nonempty := by
    rw [← Finset.card_pos, T.card_vLines]; norm_num
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, hv, single_orbit σ.toL 17 hσL (fun m hm => T.vLines_inv hm)
    (fun m hm => T.vLines_moved hm) (T.card_vLines k) hv⟩

/-- General points: on no side. -/
noncomputable def genPts : Finset P := univ.filter fun z => ∀ k, ¬ pl.inc z (T.side k)

/-- General lines: not a side and through no vertex. -/
noncomputable def genLines : Finset L :=
  univ.filter fun m => (∀ k, m ≠ T.side k) ∧ ∀ a, ¬ pl.inc (T.vtx a) m

/-- Two distinct sides meet only in a vertex. -/
lemma side_inter {k j : Fin 3} (hkj : k ≠ j) {z : P} (hk : pl.inc z (T.side k))
    (hj : pl.inc z (T.side j)) : ∃ a, z = T.vtx a := by
  -- the third vertex lies on both sides
  have hex : ∃ a : Fin 3, a ≠ k ∧ a ≠ j := by
    fin_cases k <;> fin_cases j <;> simp_all <;> decide
  obtain ⟨a, hak, haj⟩ := hex
  refine ⟨a, point_eq_of_two_lines pl (fun h => hkj (T.side_inj h)) hk hj
    ((T.inc_iff a k).mpr hak) ((T.inc_iff a j).mpr haj)⟩

lemma sidePts_disjoint {k j : Fin 3} (hkj : k ≠ j) : Disjoint (T.sidePts k) (T.sidePts j) := by
  rw [Finset.disjoint_left]
  intro z hk hj
  simp only [sidePts, Finset.mem_filter, mem_univ, true_and] at hk hj
  obtain ⟨a, ha⟩ := T.side_inter hkj hk.1 hj.1
  exact hk.2 a ha

lemma vtx_not_mem_sidePts (a k : Fin 3) : T.vtx a ∉ T.sidePts k := by
  simp [sidePts]

lemma card_genPts : T.genPts.card = 289 := by
  let nonGen : Finset P :=
    (univ.image T.vtx) ∪ T.sidePts 0 ∪ T.sidePts 1 ∪ T.sidePts 2
  have hnon : T.genPts = nonGenᶜ := by
    ext z
    simp only [genPts, nonGen, Finset.mem_filter, mem_univ, true_and, Finset.mem_compl,
      Finset.mem_union, Finset.mem_image, sidePts]
    constructor
    · intro h hz
      rcases hz with ((⟨a, rfl⟩ | ⟨h0, _⟩) | ⟨h1, _⟩) | ⟨h2, _⟩
      · have hk : ∃ k : Fin 3, k ≠ a := by fin_cases a <;> decide
        obtain ⟨k, hk⟩ := hk
        exact h k ((T.inc_iff a k).mpr hk.symm)
      · exact h 0 h0
      · exact h 1 h1
      · exact h 2 h2
    · intro h k hk
      apply h
      by_cases hv : ∃ a, z = T.vtx a
      · obtain ⟨a, ha⟩ := hv
        exact Or.inl (Or.inl (Or.inl ⟨a, ha.symm⟩))
      · push Not at hv
        fin_cases k
        · exact Or.inl (Or.inl (Or.inr ⟨hk, hv⟩))
        · exact Or.inl (Or.inr ⟨hk, hv⟩)
        · exact Or.inr ⟨hk, hv⟩
  have hcard : nonGen.card = 54 := by
    have d1 : Disjoint (univ.image T.vtx) (T.sidePts 0) := by
      rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨a, rfl⟩ := hz; exact T.vtx_not_mem_sidePts a 0
    have d2 : Disjoint ((univ.image T.vtx) ∪ T.sidePts 0) (T.sidePts 1) := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_, T.sidePts_disjoint (by decide)⟩
      rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨a, rfl⟩ := hz; exact T.vtx_not_mem_sidePts a 1
    have d3 : Disjoint ((univ.image T.vtx) ∪ T.sidePts 0 ∪ T.sidePts 1) (T.sidePts 2) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨?_, T.sidePts_disjoint (by decide)⟩, T.sidePts_disjoint (by decide)⟩
      rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨a, rfl⟩ := hz; exact T.vtx_not_mem_sidePts a 2
    simp only [nonGen]
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1, Finset.card_image_of_injective _ T.vtx_inj,
      T.card_sidePts, T.card_sidePts, T.card_sidePts]
    simp
  rw [hnon, Finset.card_compl, pl.card_points, hcard]
  norm_num

lemma vLines_disjoint {k j : Fin 3} (hkj : k ≠ j) : Disjoint (T.vLines k) (T.vLines j) := by
  rw [Finset.disjoint_left]
  intro m hk hj
  simp only [vLines, Finset.mem_filter, mem_univ, true_and] at hk hj
  have hex : ∃ i : Fin 3, i ≠ k ∧ i ≠ j := by
    fin_cases k <;> fin_cases j <;> simp_all <;> decide
  obtain ⟨i, hik, hij⟩ := hex
  have hneq : T.vtx k ≠ T.vtx j := fun h => hkj (T.vtx_inj h)
  have := line_eq_of_two_points pl hneq hk.1 hj.1
    ((T.inc_iff k i).mpr (Ne.symm hik)) ((T.inc_iff j i).mpr (Ne.symm hij))
  exact hk.2 i this

lemma side_not_mem_vLines (i k : Fin 3) : T.side i ∉ T.vLines k := by
  simp [vLines]

lemma card_genLines : T.genLines.card = 289 := by
  let nonGen : Finset L :=
    (univ.image T.side) ∪ T.vLines 0 ∪ T.vLines 1 ∪ T.vLines 2
  have hnon : T.genLines = nonGenᶜ := by
    ext m
    simp only [genLines, nonGen, Finset.mem_filter, mem_univ, true_and, Finset.mem_compl,
      Finset.mem_union, Finset.mem_image, vLines]
    constructor
    · rintro ⟨h1, h2⟩ hz
      rcases hz with ((⟨k, rfl⟩ | ⟨h0, _⟩) | ⟨h1', _⟩) | ⟨h2', _⟩
      · exact h1 k rfl
      · exact h2 0 h0
      · exact h2 1 h1'
      · exact h2 2 h2'
    · intro h
      refine ⟨fun k hk => h (Or.inl (Or.inl (Or.inl ⟨k, hk.symm⟩))), fun a ha => h ?_⟩
      by_cases hs : ∃ k, m = T.side k
      · obtain ⟨k, hk⟩ := hs
        exact Or.inl (Or.inl (Or.inl ⟨k, hk.symm⟩))
      · push Not at hs
        fin_cases a
        · exact Or.inl (Or.inl (Or.inr ⟨ha, hs⟩))
        · exact Or.inl (Or.inr ⟨ha, hs⟩)
        · exact Or.inr ⟨ha, hs⟩
  have hcard : nonGen.card = 54 := by
    have d1 : Disjoint (univ.image T.side) (T.vLines 0) := by
      rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨a, rfl⟩ := hz; exact T.side_not_mem_vLines a 0
    have d2 : Disjoint ((univ.image T.side) ∪ T.vLines 0) (T.vLines 1) := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_, T.vLines_disjoint (by decide)⟩
      rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨a, rfl⟩ := hz; exact T.side_not_mem_vLines a 1
    have d3 : Disjoint ((univ.image T.side) ∪ T.vLines 0 ∪ T.vLines 1) (T.vLines 2) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨?_, T.vLines_disjoint (by decide)⟩, T.vLines_disjoint (by decide)⟩
      rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨a, rfl⟩ := hz; exact T.side_not_mem_vLines a 2
    simp only [nonGen]
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1, Finset.card_image_of_injective _ T.side_inj,
      T.card_vLines, T.card_vLines, T.card_vLines]
    simp
  rw [hnon, Finset.card_compl, pl.card_lines, hcard]
  norm_num

lemma genPts_inv {z : P} (hz : z ∈ T.genPts) : σ.toP z ∈ T.genPts := by
  simp only [genPts, Finset.mem_filter, mem_univ, true_and] at hz ⊢
  intro k hk
  apply hz k
  have := (σ.inc_iff z (T.side k)).mp (by rwa [T.side_fixed])
  exact this

lemma genPts_moved {z : P} (hz : z ∈ T.genPts) : σ.toP z ≠ z := by
  intro h
  obtain ⟨a, ha⟩ := (T.fixedPts_eq z).mp h
  simp only [genPts, Finset.mem_filter, mem_univ, true_and] at hz
  have hk : ∃ k : Fin 3, k ≠ a := by fin_cases a <;> decide
  obtain ⟨k, hk⟩ := hk
  exact hz k (ha ▸ (T.inc_iff a k).mpr hk.symm)

lemma genLines_inv {m : L} (hm : m ∈ T.genLines) : σ.toL m ∈ T.genLines := by
  simp only [genLines, Finset.mem_filter, mem_univ, true_and] at hm ⊢
  refine ⟨fun k hk => hm.1 k ?_, fun a ha => hm.2 a ?_⟩
  · apply σ.toL.injective
    rw [hk, T.side_fixed]
  · have := (σ.inc_iff (T.vtx a) m).mpr
    have h2 := (σ.inc_iff (T.vtx a) m)
    rw [T.vtx_fixed] at h2
    exact h2.mp ha

lemma genLines_moved {m : L} (hm : m ∈ T.genLines) : σ.toL m ≠ m := by
  intro h
  obtain ⟨k, hk⟩ := (T.fixedLines_eq m).mp h
  simp only [genLines, Finset.mem_filter, mem_univ, true_and] at hm
  exact hm.1 k hk

/-- Seventeen orbits of general points, with representatives `Q_i`. -/
theorem genPts_reps (hσP : σ.toP ^ 17 = 1) :
    ∃ x : Fin 17 → P, (∀ i, x i ∈ T.genPts) ∧
      ∀ z ∈ T.genPts, ∃! ik : Fin 17 × ZMod 17, z = zact σ.toP ik.2 (x ik.1) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨r, x, hr, hx, hcov⟩ := exists_reps_on σ.toP 17 hσP T.genPts
    (fun z hz => T.genPts_inv hz) (fun z hz => T.genPts_moved hz)
  rw [T.card_genPts] at hr
  have hr17 : r = 17 := by omega
  subst hr17
  exact ⟨x, hx, hcov⟩

/-- Seventeen orbits of general lines, with representatives `Λ_j`. -/
theorem genLines_reps (hσL : σ.toL ^ 17 = 1) :
    ∃ x : Fin 17 → L, (∀ j, x j ∈ T.genLines) ∧
      ∀ m ∈ T.genLines, ∃! jk : Fin 17 × ZMod 17, m = zact σ.toL jk.2 (x jk.1) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨r, x, hr, hx, hcov⟩ := exists_reps_on σ.toL 17 hσL T.genLines
    (fun z hz => T.genLines_inv hz) (fun z hz => T.genLines_moved hz)
  rw [T.card_genLines] at hr
  have hr17 : r = 17 := by omega
  subst hr17
  exact ⟨x, hx, hcov⟩

/-- A general line meets the side `k` in exactly one point of `S_k`. -/
lemma genLine_meets_side {m : L} (hm : m ∈ T.genLines) (k : Fin 3) :
    ∃! z : P, z ∈ T.sidePts k ∧ pl.inc z m := by
  simp only [genLines, Finset.mem_filter, mem_univ, true_and] at hm
  obtain ⟨z, ⟨hzm, hzk⟩, huniq⟩ := pl.point_on m (T.side k) (hm.1 k)
  refine ⟨z, ⟨?_, hzm⟩, ?_⟩
  · simp only [sidePts, Finset.mem_filter, mem_univ, true_and]
    exact ⟨hzk, fun a h => hm.2 a (h ▸ hzm)⟩
  · rintro z' ⟨hz'S, hz'm⟩
    simp only [sidePts, Finset.mem_filter, mem_univ, true_and] at hz'S
    exact huniq z' ⟨hz'm, hz'S.1⟩

/-- A general point lies on exactly one line of `V_k`. -/
lemma genPt_on_vLine {z : P} (hz : z ∈ T.genPts) (k : Fin 3) :
    ∃! m : L, m ∈ T.vLines k ∧ pl.inc z m := by
  simp only [genPts, Finset.mem_filter, mem_univ, true_and] at hz
  have hne : T.vtx k ≠ z := by
    intro h
    have hk : ∃ j : Fin 3, j ≠ k := by fin_cases k <;> decide
    obtain ⟨j, hj⟩ := hk
    exact hz j (h ▸ (T.inc_iff k j).mpr hj.symm)
  obtain ⟨m, ⟨hvm, hzm⟩, huniq⟩ := pl.line_through (T.vtx k) z hne
  refine ⟨m, ⟨?_, hzm⟩, ?_⟩
  · simp only [vLines, Finset.mem_filter, mem_univ, true_and]
    exact ⟨hvm, fun j hj => hz j (hj ▸ hzm)⟩
  · rintro m' ⟨hm'V, hm'z⟩
    simp only [vLines, Finset.mem_filter, mem_univ, true_and] at hm'V
    exact huniq m' ⟨hm'V.1, hm'z⟩

end Tri

end Plane18
