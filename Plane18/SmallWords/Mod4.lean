import Plane18.SmallWords.W30

/-!
# Lemma `mod4` of `small-words.tex`

For a projective plane of order `n ≡ 2 (mod 4)`:

* `IsEvenSet.card_mod_four`: every even set has size `≡ 0 (mod 4)`;
* `IsEvenSet.even_card_inter`: two even sets meet in an even number of points;
* `IsHyperoval.inter`: two distinct hyperovals meet in an even number `k` of points, `2k ≤ n + 2`;
* `IsHyperoval.extremal`: if `2k = n + 2`, the symmetric difference is a hyperoval, every line
  meets `(A, B, C) = (H₁ ∩ H₂, H₁ \ H₂, H₂ \ H₁)` in `(0,0,0)`, `(2,0,0)`, `(0,2,0)`, `(0,0,2)`
  or `(1,1,1)`, and the lines of type `(1,1,1)` define a Latin square
  (`IsHyperoval.latin`: any two points of different parts lie on such a line with a unique
  point of the third part).

The paper derives the first two from the self-duality of the extended binary code
(MacWilliams–Sloane–Thompson).  Here they are proved by counting instead:
`∑_ℓ (m_ℓ² - 2 m_ℓ) ≡ 0 (mod 8)` for even `m_ℓ = |ℓ ∩ S|` gives `|S|(|S| - n - 2) ≡ 0 (mod 8)`.
No coding theory is needed.
-/

open Finset
open scoped Classical

namespace Plane18

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-- An even set: every line meets `S` in an even number of points. -/
def IsEvenSet (pl : ProjectivePlane P L n) (S : Finset P) : Prop := ∀ ℓ : L, Even (pl.meet S ℓ)

/-- A hyperoval: an even set of `n + 2` points. -/
def IsHyperoval (pl : ProjectivePlane P L n) (H : Finset P) : Prop :=
  pl.IsEvenSet H ∧ H.card = n + 2

variable {pl : ProjectivePlane P L n}

lemma meet_inter_add_sdiff (X Y : Finset P) (ℓ : L) :
    pl.meet X ℓ = pl.meet (X ∩ Y) ℓ + pl.meet (X \ Y) ℓ := by
  unfold meet
  have e1 : (X ∩ Y).filter (fun x => pl.inc x ℓ) = (X.filter fun x => pl.inc x ℓ) ∩ Y := by
    ext; simp only [mem_filter, mem_inter]; tauto
  have e2 : (X \ Y).filter (fun x => pl.inc x ℓ) = (X.filter fun x => pl.inc x ℓ) \ Y := by
    ext; simp only [mem_filter, mem_sdiff]; tauto
  rw [e1, e2]
  have := Finset.card_sdiff_add_card_inter (X.filter fun x => pl.inc x ℓ) Y
  omega

lemma meet_union_of_disjoint {X Y : Finset P} (h : Disjoint X Y) (ℓ : L) :
    pl.meet (X ∪ Y) ℓ = pl.meet X ℓ + pl.meet Y ℓ := by
  unfold meet
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

lemma disjoint_sdiff_sdiff' (X Y : Finset P) : Disjoint (X \ Y) (Y \ X) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1

/-- `|X △ Y| + 2 |X ∩ Y| = |X| + |Y|`. -/
lemma card_symmDiff_add (X Y : Finset P) :
    ((X \ Y) ∪ (Y \ X)).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  rw [card_union_of_disjoint (disjoint_sdiff_sdiff' X Y)]
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  omega

lemma meet_symmDiff_add (X Y : Finset P) (ℓ : L) :
    pl.meet ((X \ Y) ∪ (Y \ X)) ℓ + 2 * pl.meet (X ∩ Y) ℓ = pl.meet X ℓ + pl.meet Y ℓ := by
  rw [meet_union_of_disjoint (disjoint_sdiff_sdiff' X Y), meet_inter_add_sdiff X Y ℓ,
    meet_inter_add_sdiff Y X ℓ, Finset.inter_comm Y X]
  omega

lemma IsEvenSet.symmDiff {X Y : Finset P} (hX : pl.IsEvenSet X) (hY : pl.IsEvenSet Y) :
    pl.IsEvenSet ((X \ Y) ∪ (Y \ X)) := by
  intro ℓ
  have h := meet_symmDiff_add (pl := pl) X Y ℓ
  have hx := Nat.even_iff.mp (hX ℓ)
  have hy := Nat.even_iff.mp (hY ℓ)
  rw [Nat.even_iff]
  omega

lemma zmod8_key : ∀ a b : ZMod 8, (b = 2 ∨ b = 6) → a * (b + a) - 2 * (b + 1) * a = 0 →
    a = 0 ∨ a = 4 := by decide

/-- **Lemma `mod4`**, first part: for `n ≡ 2 (mod 4)` an even set has size `≡ 0 (mod 4)`. -/
theorem IsEvenSet.card_mod_four (hn : n % 4 = 2) {S : Finset P} (hS : pl.IsEvenSet S) :
    S.card % 4 = 0 := by
  have h1 := pl.sum_meet S
  have h2 := pl.sum_meet_sq S
  have h8 : (8 : ℤ) ∣ ∑ ℓ, ((pl.meet S ℓ : ℤ) ^ 2 - 2 * pl.meet S ℓ) := by
    apply Finset.dvd_sum
    intro ℓ _
    obtain ⟨k, hk⟩ := hS ℓ
    rw [hk]
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self ((k : ℤ) - 1)
    exact ⟨r, by push_cast; linear_combination 4 * hr⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h8
  have e1 : ∑ ℓ, (pl.meet S ℓ : ℤ) ^ 2 = (S.card : ℤ) * (n + S.card) := by exact_mod_cast h2
  have e2 : ∑ ℓ, (pl.meet S ℓ : ℤ) = (n + 1) * (S.card : ℤ) := by exact_mod_cast h1
  rw [e1, e2] at h8
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
  push_cast at hz
  have hn8 : (n : ZMod 8) = 2 ∨ (n : ZMod 8) = 6 := by
    rw [← ZMod.natCast_mod n 8]
    have : n % 8 = 2 ∨ n % 8 = 6 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  have key := zmod8_key (S.card : ZMod 8) (n : ZMod 8) hn8 (by linear_combination hz)
  have hv : (S.card : ZMod 8).val = S.card % 8 := ZMod.val_natCast _ _
  rcases key with h | h <;> rw [h] at hv
  · have : (0 : ZMod 8).val = 0 := rfl
    omega
  · have : (4 : ZMod 8).val = 4 := rfl
    omega

/-- **Lemma `mod4`**, second part: two even sets meet in an even number of points. -/
theorem IsEvenSet.even_card_inter (hn : n % 4 = 2) {X Y : Finset P} (hX : pl.IsEvenSet X)
    (hY : pl.IsEvenSet Y) : Even (X ∩ Y).card := by
  have h := card_symmDiff_add X Y
  have h1 := hX.card_mod_four hn
  have h2 := hY.card_mod_four hn
  have h3 := (hX.symmDiff hY).card_mod_four hn
  rw [Nat.even_iff]
  omega

/-- A nonempty even set has at least `n + 2` points. -/
theorem IsEvenSet.card_ge {S : Finset P} (hS : pl.IsEvenSet S) (hne : S.Nonempty) :
    n + 2 ≤ S.card := by
  obtain ⟨x, hx⟩ := hne
  have hs : ∑ ℓ ∈ pl.pencil x, pl.meet S ℓ = _ := pl.sum_meet_pencil S x
  rw [if_pos hx] at hs
  have hge : ∀ ℓ ∈ pl.pencil x, 2 ≤ pl.meet S ℓ := by
    intro ℓ hℓ
    have h1 := pl.one_le_meet hx ((pl.mem_pencil).mp hℓ)
    have h2 := Nat.even_iff.mp (hS ℓ)
    omega
  have := Finset.card_nsmul_le_sum (pl.pencil x) (fun ℓ => pl.meet S ℓ) 2 hge
  rw [pl.card_pencil, smul_eq_mul] at this
  omega

/-- A hyperoval meets every line in `0` or `2` points. -/
theorem IsHyperoval.meet_eq {H : Finset P} (hH : pl.IsHyperoval H) (ℓ : L) :
    pl.meet H ℓ = 0 ∨ pl.meet H ℓ = 2 := by
  by_cases h0 : pl.meet H ℓ = 0
  · exact Or.inl h0
  right
  obtain ⟨x, hx, hxl⟩ := pl.exists_mem_of_one_le_meet (by omega : 1 ≤ pl.meet H ℓ)
  have hs := pl.sum_meet_pencil H x
  rw [if_pos hx, hH.2] at hs
  have hl : ℓ ∈ pl.pencil x := (pl.mem_pencil).mpr hxl
  rw [← Finset.add_sum_erase _ _ hl] at hs
  have hge : ∀ k ∈ (pl.pencil x).erase ℓ, 2 ≤ pl.meet H k := by
    intro k hk
    have h1 := pl.one_le_meet hx ((pl.mem_pencil).mp (Finset.mem_of_mem_erase hk))
    have h2 := Nat.even_iff.mp (hH.1 k)
    omega
  have := Finset.card_nsmul_le_sum ((pl.pencil x).erase ℓ) (fun k => pl.meet H k) 2 hge
  rw [Finset.card_erase_of_mem hl, pl.card_pencil, smul_eq_mul] at this
  have h2 := Nat.even_iff.mp (hH.1 ℓ)
  have h1 := pl.one_le_meet hx hxl
  have : (n + 1 - 1) = n := by omega
  omega

/-- **Lemma `mod4`**, hyperovals: two distinct hyperovals meet in an even number `k` of points
with `2k ≤ n + 2`. -/
theorem IsHyperoval.inter (hn : n % 4 = 2) {H₁ H₂ : Finset P} (h₁ : pl.IsHyperoval H₁)
    (h₂ : pl.IsHyperoval H₂) (hne : H₁ ≠ H₂) :
    Even (H₁ ∩ H₂).card ∧ 2 * (H₁ ∩ H₂).card ≤ n + 2 := by
  refine ⟨h₁.1.even_card_inter hn h₂.1, ?_⟩
  have hT := h₁.1.symmDiff h₂.1
  have hTne : ((H₁ \ H₂) ∪ (H₂ \ H₁)).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hc
    exact hne (Finset.Subset.antisymm hc.1 hc.2)
  have := hT.card_ge hTne
  have h := card_symmDiff_add H₁ H₂
  rw [h₁.2, h₂.2] at h
  omega

/-- If every line through `x ∈ X` and `y ∈ Y` meets `Z` in one point, then `x`, `y` are
collinear with a unique point of `Z`. -/
lemma unique_third {X Y Z : Finset P} (hXY : Disjoint X Y)
    (htype : ∀ ℓ, 1 ≤ pl.meet X ℓ → 1 ≤ pl.meet Y ℓ → pl.meet Z ℓ = 1) {x y : P} (hx : x ∈ X)
    (hy : y ∈ Y) : ∃! z, z ∈ Z ∧ ∃ ℓ, pl.inc x ℓ ∧ pl.inc y ℓ ∧ pl.inc z ℓ := by
  have hxy : x ≠ y := by rintro rfl; exact Finset.disjoint_left.mp hXY hx hy
  obtain ⟨ℓ, ⟨hxl, hyl⟩, -⟩ := pl.line_through x y hxy
  have h1 := htype ℓ (pl.one_le_meet hx hxl) (pl.one_le_meet hy hyl)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hzZ : z ∈ Z.filter fun w => pl.inc w ℓ := by rw [hz]; exact mem_singleton_self z
  refine ⟨z, ⟨(mem_filter.mp hzZ).1, ℓ, hxl, hyl, (mem_filter.mp hzZ).2⟩, ?_⟩
  rintro z' ⟨hz'Z, ℓ', hxl', hyl', hzl'⟩
  have e : ℓ' = ℓ := pl.line_unique hxy hxl' hyl' hxl hyl
  subst e
  have : z' ∈ Z.filter fun w => pl.inc w ℓ' := mem_filter.mpr ⟨hz'Z, hzl'⟩
  rw [hz] at this
  exact mem_singleton.mp this

/-- **Lemma `mod4`**, extremal case: if two hyperovals meet in `k` points with `2k = n + 2`,
their symmetric difference is a hyperoval, `|A| = |B| = |C| = k` and every line meets
`(A, B, C) = (H₁ ∩ H₂, H₁ \ H₂, H₂ \ H₁)` in `(0,0,0)`, `(2,0,0)`, `(0,2,0)`, `(0,0,2)` or
`(1,1,1)`. -/
theorem IsHyperoval.extremal {H₁ H₂ : Finset P} (h₁ : pl.IsHyperoval H₁)
    (h₂ : pl.IsHyperoval H₂) (hk : 2 * (H₁ ∩ H₂).card = n + 2) :
    pl.IsHyperoval ((H₁ \ H₂) ∪ (H₂ \ H₁)) ∧
    (H₁ \ H₂).card = (H₁ ∩ H₂).card ∧ (H₂ \ H₁).card = (H₁ ∩ H₂).card ∧
    ∀ ℓ, (pl.meet (H₁ ∩ H₂) ℓ = 0 ∧ pl.meet (H₁ \ H₂) ℓ = 0 ∧ pl.meet (H₂ \ H₁) ℓ = 0) ∨
      (pl.meet (H₁ ∩ H₂) ℓ = 2 ∧ pl.meet (H₁ \ H₂) ℓ = 0 ∧ pl.meet (H₂ \ H₁) ℓ = 0) ∨
      (pl.meet (H₁ ∩ H₂) ℓ = 0 ∧ pl.meet (H₁ \ H₂) ℓ = 2 ∧ pl.meet (H₂ \ H₁) ℓ = 0) ∨
      (pl.meet (H₁ ∩ H₂) ℓ = 0 ∧ pl.meet (H₁ \ H₂) ℓ = 0 ∧ pl.meet (H₂ \ H₁) ℓ = 2) ∨
      (pl.meet (H₁ ∩ H₂) ℓ = 1 ∧ pl.meet (H₁ \ H₂) ℓ = 1 ∧ pl.meet (H₂ \ H₁) ℓ = 1) := by
  have c1 := Finset.card_sdiff_add_card_inter H₁ H₂
  have c2 := Finset.card_sdiff_add_card_inter H₂ H₁
  rw [Finset.inter_comm H₂ H₁] at c2
  have hc := card_symmDiff_add H₁ H₂
  rw [h₁.2] at c1
  rw [h₂.2] at c2
  have hT : pl.IsHyperoval ((H₁ \ H₂) ∪ (H₂ \ H₁)) :=
    ⟨h₁.1.symmDiff h₂.1, by rw [h₁.2, h₂.2] at hc; omega⟩
  refine ⟨hT, by omega, by omega, fun ℓ => ?_⟩
  have m1 := meet_inter_add_sdiff (pl := pl) H₁ H₂ ℓ
  have m2 := meet_inter_add_sdiff (pl := pl) H₂ H₁ ℓ
  rw [Finset.inter_comm H₂ H₁] at m2
  have m3 := meet_union_of_disjoint (pl := pl) (disjoint_sdiff_sdiff' H₁ H₂) ℓ
  have t1 := h₁.meet_eq ℓ
  have t2 := h₂.meet_eq ℓ
  have t3 := hT.meet_eq ℓ
  omega

/-- **Lemma `mod4`**, the Latin square: in the extremal case, two points from different parts
among `A = H₁ ∩ H₂`, `B = H₁ \ H₂`, `C = H₂ \ H₁` are collinear with a unique point of the third
part (so `(a, b) ↦ c` is a Latin square of order `k`). -/
theorem IsHyperoval.latin {H₁ H₂ : Finset P} (h₁ : pl.IsHyperoval H₁)
    (h₂ : pl.IsHyperoval H₂) (hk : 2 * (H₁ ∩ H₂).card = n + 2) :
    (∀ a ∈ H₁ ∩ H₂, ∀ b ∈ H₁ \ H₂,
      ∃! c, c ∈ H₂ \ H₁ ∧ ∃ ℓ, pl.inc a ℓ ∧ pl.inc b ℓ ∧ pl.inc c ℓ) ∧
    (∀ a ∈ H₁ ∩ H₂, ∀ c ∈ H₂ \ H₁,
      ∃! b, b ∈ H₁ \ H₂ ∧ ∃ ℓ, pl.inc a ℓ ∧ pl.inc c ℓ ∧ pl.inc b ℓ) ∧
    (∀ b ∈ H₁ \ H₂, ∀ c ∈ H₂ \ H₁,
      ∃! a, a ∈ H₁ ∩ H₂ ∧ ∃ ℓ, pl.inc b ℓ ∧ pl.inc c ℓ ∧ pl.inc a ℓ) := by
  have ht := (h₁.extremal h₂ hk).2.2.2
  have dAB : Disjoint (H₁ ∩ H₂) (H₁ \ H₂) := by
    rw [Finset.disjoint_left]; intro x h h'; exact (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have dAC : Disjoint (H₁ ∩ H₂) (H₂ \ H₁) := by
    rw [Finset.disjoint_left]; intro x h h'; exact (mem_sdiff.mp h').2 (mem_inter.mp h).1
  refine ⟨fun a ha b hb => unique_third dAB (fun ℓ h h' => ?_) ha hb,
    fun a ha c hc => unique_third dAC (fun ℓ h h' => ?_) ha hc,
    fun b hb c hc => unique_third (disjoint_sdiff_sdiff' H₁ H₂) (fun ℓ h h' => ?_) hb hc⟩ <;>
  · have := ht ℓ; omega

end ProjectivePlane

end Plane18
