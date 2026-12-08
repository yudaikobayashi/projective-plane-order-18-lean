import Plane18.FixedStructure
import Plane18.SmallWords.Hadel

/-!
# No collineation of order 2 when `n ≡ 2 (mod 4)`, `n > 2` (Hughes 1957)

Notes: `plane11-work/code18/theory/o2inv/NOTES.md`, Step 3.  Main results: `no_involution`
(`n ≡ 2 (mod 4)`, `n > 2`, `σ.toP ^ 2 = 1 → σ.toP = 1`) and `no_involution_18`.

* `false_of_elation`: an involutory elation (axis `A`, centre `C ∈ A`, the fixed points are
  exactly the points of `A`, every line through `C` is fixed) is impossible.  For three lines
  `m₁, m₂, m₃` through `C` other than `A`, a sign `s` with `s (σ x) = - s x` on the non-fixed
  points gives `±1` vectors `uᵢ(ℓ) = s (ℓ ∩ mᵢ)` on a transversal `T` of the `n²/2` pairs
  `{ℓ, σ ℓ}` of lines not through `C`; they are pairwise orthogonal, so `4 ∣ n²/2`
  (`Hadel.four_dvd_card_of_three`).
* `false_of_homology`: a fixed point off a pointwise fixed line (and no other fixed point)
  contradicts the parity of the fixed points on a line through it (`n` even).
* `false_of_fixed_quadrangle` (Baer): with a fixed quadrangle, all fixed lines carry the same
  number `K` of fixed points (`card_fixed_on_line_eq` through the quadrangle); counting the
  non-fixed points (each on exactly one fixed line) and the pairs of fixed points gives
  `(n + 1 - K) ((K - 1)² - n) = 0`, so `σ = 1` or `n` is a square.  No subplane is constructed.
* `no_involution`: without a fixed quadrangle the fixed points lie on a line `A` plus one point
  (`exists_line_point`); every line has a fixed point, so `A` is pointwise fixed; then either
  homology, or an elation whose centre is `A ∩ x σx` for any non-fixed `x`.
-/

open Finset
open scoped Classical

namespace Plane18

namespace Involution

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-! ### A sum over a set split into pairs `{a, g a}` -/

/-- The half of `S` where `a` comes before `g a`. -/
noncomputable def half {α : Type*} [Fintype α] (g : α → α) (S : Finset α) : Finset α :=
  S.filter fun a => Fintype.equivFin α a < Fintype.equivFin α (g a)

/-- If an involution `g` without fixed points preserves `S` and `f ∘ g = f` on `S`, then
`∑_S f = 2 ∑_{half} f`. -/
theorem sum_eq_two_mul_sum_half {α : Type*} [Fintype α] (g : α → α) (hg : ∀ a, g (g a) = a)
    (S : Finset α) (hS : ∀ a ∈ S, g a ∈ S) (hfix : ∀ a ∈ S, g a ≠ a) (f : α → ℤ)
    (hf : ∀ a ∈ S, f (g a) = f a) :
    ∑ a ∈ S, f a = 2 * ∑ a ∈ half g S, f a := by
  set e := Fintype.equivFin α
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a => e a < e (g a))]
  have : ∑ a ∈ S.filter (fun a => ¬ e a < e (g a)), f a = ∑ a ∈ half g S, f a := by
    refine Finset.sum_nbij' g g ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [half, Finset.mem_filter] at ha ⊢
      refine ⟨hS a ha.1, ?_⟩
      rw [hg]
      exact lt_of_le_of_ne (not_lt.mp ha.2) (fun h => hfix a ha.1 (e.injective h))
    · intro a ha
      simp only [half, Finset.mem_filter] at ha ⊢
      refine ⟨hS a ha.1, ?_⟩
      rw [hg]
      exact not_lt.mpr ha.2.le
    · intro a _; exact hg a
    · intro a _; exact hg a
    · intro a ha
      simp only [Finset.mem_filter] at ha
      exact (hf a ha.1).symm
  rw [this, two_mul]
  rfl

/-! ### Geometry helpers -/

section geometry

variable (pl : ProjectivePlane P L n)

lemma exists_point_on_ne (hn : 2 ≤ n) (ℓ : L) (x1 x2 : P) :
    ∃ y, pl.inc y ℓ ∧ y ≠ x1 ∧ y ≠ x2 := by
  by_contra h
  push Not at h
  have hsub : (univ.filter fun x => pl.inc x ℓ) ⊆ {x1, x2} := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    by_cases h1 : y = x1
    · simp [h1]
    · simp [h y hy h1]
  have h1 := Finset.card_le_card hsub
  rw [pl.card_on_line] at h1
  have h2 : ({x1, x2} : Finset P).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

lemma exists_line_through_ne (hn : 2 ≤ n) (x : P) (l1 l2 : L) :
    ∃ ℓ, pl.inc x ℓ ∧ ℓ ≠ l1 ∧ ℓ ≠ l2 := by
  by_contra h
  push Not at h
  have hsub : (univ.filter fun ℓ => pl.inc x ℓ) ⊆ {l1, l2} := by
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    by_cases h1 : ℓ = l1
    · simp [h1]
    · simp [h ℓ hℓ h1]
  have h1 := Finset.card_le_card hsub
  rw [pl.card_through] at h1
  have h2 : ({l1, l2} : Finset L).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

/-- Two lines with the same points are equal. -/
lemma line_ext (hn : 1 ≤ n) {ℓ m : L} (h : ∀ x, pl.inc x ℓ ↔ pl.inc x m) : ℓ = m := by
  by_contra hne
  have h1 : 1 < (univ.filter fun x => pl.inc x ℓ).card := by rw [pl.card_on_line]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  simp only [mem_filter, mem_univ, true_and] at hx hy
  exact hxy (point_eq_of_two_lines pl hne hx ((h x).mp hx) hy ((h y).mp hy))

/-- The intersection of two lines. -/
noncomputable def meet [Nonempty P] (ℓ m : L) : P :=
  Classical.epsilon fun x => pl.inc x ℓ ∧ pl.inc x m

/-- The line through two points. -/
noncomputable def join [Nonempty L] (x y : P) : L :=
  Classical.epsilon fun ℓ => pl.inc x ℓ ∧ pl.inc y ℓ

lemma meet_spec [Nonempty P] {ℓ m : L} (h : ℓ ≠ m) :
    pl.inc (meet pl ℓ m) ℓ ∧ pl.inc (meet pl ℓ m) m :=
  Classical.epsilon_spec (pl.point_on ℓ m h).exists

lemma join_spec [Nonempty L] {x y : P} (h : x ≠ y) :
    pl.inc x (join pl x y) ∧ pl.inc y (join pl x y) :=
  Classical.epsilon_spec (pl.line_through x y h).exists

lemma eq_meet [Nonempty P] {ℓ m : L} (h : ℓ ≠ m) {x : P} (hx : pl.inc x ℓ) (hxm : pl.inc x m) :
    x = meet pl ℓ m :=
  point_eq_of_two_lines pl h hx hxm (meet_spec pl h).1 (meet_spec pl h).2

lemma eq_join [Nonempty L] {x y : P} (h : x ≠ y) {ℓ : L} (hx : pl.inc x ℓ) (hy : pl.inc y ℓ) :
    ℓ = join pl x y :=
  line_eq_of_two_points pl h hx hy (join_spec pl h).1 (join_spec pl h).2

end geometry

/-! ### The elation case -/

section elation

variable {pl : ProjectivePlane P L n}

/-- **No involutory elation** when `n ≡ 2 (mod 4)`, `n > 2`. -/
theorem false_of_elation (hn4 : n % 4 = 2) (hn : 2 < n) (σ : Collineation pl)
    (hσ2 : ∀ x, σ.toP (σ.toP x) = x) (hσL2 : ∀ ℓ, σ.toL (σ.toL ℓ) = ℓ)
    {A : L} {C : P} (hCA : pl.inc C A)
    (hfix : ∀ x, σ.toP x = x ↔ pl.inc x A)
    (hlines : ∀ ℓ, pl.inc C ℓ → σ.toL ℓ = ℓ) : False := by
  have : Nonempty P := ⟨C⟩
  have : Nonempty L := ⟨A⟩
  have hCfix : σ.toP C = C := (hfix C).mpr hCA
  -- lines not through `C` are not fixed
  have hnf : ∀ ℓ, ¬ pl.inc C ℓ → σ.toL ℓ ≠ ℓ := by
    intro ℓ hCℓ hℓ
    have hℓA : ℓ ≠ A := fun h => hCℓ (h ▸ hCA)
    obtain ⟨y, hyℓ, hy1, -⟩ := exists_point_on_ne pl (by omega) ℓ (meet pl ℓ A) (meet pl ℓ A)
    have hyA : ¬ pl.inc y A := fun h => hy1 (eq_meet pl hℓA hyℓ h)
    have hyC : C ≠ y := fun h => hCℓ (h ▸ hyℓ)
    have hm := join_spec pl hyC
    have hne : ℓ ≠ join pl C y := fun h => hCℓ (h ▸ hm.1)
    have := σ.fixed_point_of_fixed_lines hℓ (hlines _ hm.1) hne hyℓ hm.2
    exact hyA ((hfix y).mp this)
  -- the sign `s`
  set e := Fintype.equivFin P
  set s : P → ℤ := fun x => if e x < e (σ.toP x) then 1 else -1 with hs_def
  have hs : ∀ x, s x = 1 ∨ s x = -1 := fun x => by
    simp only [hs_def]; split_ifs <;> simp
  have hsanti : ∀ x, σ.toP x ≠ x → s (σ.toP x) = - s x := by
    intro x hx
    have hne : e x ≠ e (σ.toP x) := fun h => hx (e.injective h).symm
    simp only [hs_def, hσ2]
    by_cases h : e x < e (σ.toP x)
    · have h' : ¬ e (σ.toP x) < e x := not_lt.mpr h.le
      simp [h, h']
    · have h' : e (σ.toP x) < e x := lt_of_le_of_ne (not_lt.mp h) hne.symm
      simp [h, h']
  -- points of a line through `C` other than `A`, other than `C`, are not fixed
  have hmove : ∀ m x, pl.inc C m → m ≠ A → pl.inc x m → x ≠ C → σ.toP x ≠ x := by
    intro m x hCm hmA hxm hxC hfx
    exact hxC (point_eq_of_two_lines pl hmA hxm ((hfix x).mp hfx) hCm hCA)
  -- `∑ s = 0` over a line through `C` minus `C`
  have hsum0 : ∀ m, pl.inc C m → m ≠ A →
      ∑ x ∈ univ.filter (fun x => pl.inc x m ∧ x ≠ C), s x = 0 := by
    intro m hCm hmA
    have hmfix := hlines m hCm
    refine Finset.sum_involution (fun x _ => σ.toP x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [hsanti x (hmove m x hCm hmA hx.1 hx.2)]; ring
    · intro x hx _
      simp only [mem_filter, mem_univ, true_and] at hx
      exact hmove m x hCm hmA hx.1 hx.2
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨?_, fun h => hx.2 ?_⟩
      · have := (σ.inc_iff x m).mpr hx.1; rwa [hmfix] at this
      · have := congrArg σ.toP h; rwa [hσ2, hCfix] at this
    · intro x _; exact hσ2 x
  -- three lines through `C` other than `A`
  have hcardC : ((univ.filter fun ℓ => pl.inc C ℓ).erase A).card = n := by
    rw [Finset.card_erase_of_mem (by simpa using hCA), pl.card_through]; simp
  obtain ⟨m1, hm1, m2, hm2, m3, hm3, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by rw [hcardC]; omega)
  simp only [mem_erase, mem_filter, mem_univ, true_and] at hm1 hm2 hm3
  -- the lines not through `C`, and the half `T`
  set Λ : Finset L := univ.filter fun ℓ => ¬ pl.inc C ℓ with hΛ_def
  have hΛmem : ∀ ℓ, ℓ ∈ Λ ↔ ¬ pl.inc C ℓ := by intro ℓ; simp [hΛ_def]
  have hΛσ : ∀ ℓ ∈ Λ, σ.toL ℓ ∈ Λ := by
    intro ℓ hℓ
    rw [hΛmem] at hℓ ⊢
    intro h
    rw [← hCfix, σ.inc_iff] at h
    exact hℓ h
  have hΛfix : ∀ ℓ ∈ Λ, σ.toL ℓ ≠ ℓ := fun ℓ hℓ => hnf ℓ ((hΛmem ℓ).mp hℓ)
  have hcardΛ : Λ.card = n ^ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset L))
      (fun ℓ => pl.inc C ℓ)
    rw [pl.card_through, card_univ, pl.card_lines] at this
    simp only [hΛ_def]
    omega
  set T := half σ.toL Λ with hT_def
  have hhalf := sum_eq_two_mul_sum_half σ.toL hσL2 Λ hΛσ hΛfix
  have hcardT : 2 * T.card = n ^ 2 := by
    have h := hhalf (fun _ => 1) (fun _ _ => rfl)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [hcardΛ] at h
    exact_mod_cast h.symm
  -- `u_m (σ ℓ) = - u_m ℓ`
  have hmeetσ : ∀ m, pl.inc C m → m ≠ A → ∀ ℓ ∈ Λ,
      s (meet pl (σ.toL ℓ) m) = - s (meet pl ℓ m) := by
    intro m hCm hmA ℓ hℓ
    have hCℓ := (hΛmem ℓ).mp hℓ
    have hℓm : ℓ ≠ m := fun h => hCℓ (h ▸ hCm)
    have hmfix := hlines m hCm
    have hσℓm : σ.toL ℓ ≠ m := fun h => hℓm (by rw [← hσL2 ℓ, h, hmfix])
    have hsp := meet_spec pl hℓm
    have heq : σ.toP (meet pl ℓ m) = meet pl (σ.toL ℓ) m := by
      apply eq_meet pl hσℓm
      · exact (σ.inc_iff _ _).mpr hsp.1
      · have := (σ.inc_iff _ _).mpr hsp.2; rwa [hmfix] at this
    rw [← heq]
    exact hsanti _ (hmove m _ hCm hmA hsp.2 (fun h => hCℓ (h ▸ hsp.1)))
  -- the product formula
  have hprod : ∀ mi mj, pl.inc C mi → pl.inc C mj → mi ≠ mj →
      ∑ ℓ ∈ Λ, s (meet pl ℓ mi) * s (meet pl ℓ mj)
        = (∑ x ∈ univ.filter (fun x => pl.inc x mi ∧ x ≠ C), s x) *
          (∑ y ∈ univ.filter (fun y => pl.inc y mj ∧ y ≠ C), s y) := by
    intro mi mj hCi hCj hij
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hxy : ∀ x y, pl.inc x mi → x ≠ C → pl.inc y mj → x ≠ y := by
      intro x y hx hxC hy h
      exact hxC (point_eq_of_two_lines pl hij hx (h ▸ hy) hCi hCj)
    have hjoin : ∀ x y, pl.inc x mi → x ≠ C → pl.inc y mj → y ≠ C →
        ¬ pl.inc C (join pl x y) := by
      intro x y hx hxC hy hyC h
      have hsp := join_spec pl (hxy x y hx hxC hy)
      have e1 := line_eq_of_two_points pl (Ne.symm hxC) h hsp.1 hCi hx
      exact hyC (point_eq_of_two_lines pl hij (e1 ▸ hsp.2) hy hCi hCj)
    refine Finset.sum_nbij' (fun ℓ => (meet pl ℓ mi, meet pl ℓ mj))
      (fun p => join pl p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      have hCℓ := (hΛmem ℓ).mp hℓ
      have hi := meet_spec pl (fun h : ℓ = mi => hCℓ (h ▸ hCi))
      have hj := meet_spec pl (fun h : ℓ = mj => hCℓ (h ▸ hCj))
      simp only [mem_product, mem_filter, mem_univ, true_and]
      exact ⟨⟨hi.2, fun h => hCℓ (h ▸ hi.1)⟩, ⟨hj.2, fun h => hCℓ (h ▸ hj.1)⟩⟩
    · rintro ⟨x, y⟩ hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp
      exact (hΛmem _).mpr (hjoin x y hp.1.1 hp.1.2 hp.2.1 hp.2.2)
    · intro ℓ hℓ
      have hCℓ := (hΛmem ℓ).mp hℓ
      have hi := meet_spec pl (fun h : ℓ = mi => hCℓ (h ▸ hCi))
      have hj := meet_spec pl (fun h : ℓ = mj => hCℓ (h ▸ hCj))
      have hne : meet pl ℓ mi ≠ meet pl ℓ mj :=
        hxy _ _ hi.2 (fun h => hCℓ (h ▸ hi.1)) hj.2
      exact (eq_join pl hne hi.1 hj.1).symm
    · rintro ⟨x, y⟩ hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp
      have hne := hxy x y hp.1.1 hp.1.2 hp.2.1
      have hsp := join_spec pl hne
      have hC := hjoin x y hp.1.1 hp.1.2 hp.2.1 hp.2.2
      have hi : join pl x y ≠ mi := fun h => hC (h ▸ hCi)
      have hj : join pl x y ≠ mj := fun h => hC (h ▸ hCj)
      simp only [Prod.mk.injEq]
      exact ⟨(eq_meet pl hi hsp.1 hp.1.1).symm, (eq_meet pl hj hsp.2 hp.2.1).symm⟩
    · intro ℓ _; rfl
  -- orthogonality on `T`
  have horth : ∀ mi mj, pl.inc C mi → pl.inc C mj → mi ≠ mj → mi ≠ A → mj ≠ A →
      ∑ ℓ ∈ T, s (meet pl ℓ mi) * s (meet pl ℓ mj) = 0 := by
    intro mi mj hCi hCj hij hiA hjA
    have h := hhalf (fun ℓ => s (meet pl ℓ mi) * s (meet pl ℓ mj)) (by
      intro ℓ hℓ
      rw [hmeetσ mi hCi hiA ℓ hℓ, hmeetσ mj hCj hjA ℓ hℓ]; ring)
    rw [hprod mi mj hCi hCj hij, hsum0 mi hCi hiA, zero_mul] at h
    linarith
  -- the Hadamard core
  have h4 := Hadel.four_dvd_card_of_three (κ := {ℓ // ℓ ∈ T})
    (fun ℓ => s (meet pl ℓ.val m1)) (fun ℓ => s (meet pl ℓ.val m2)) (fun ℓ => s (meet pl ℓ.val m3))
    (fun ℓ => hs _) (fun ℓ => hs _) (fun ℓ => hs _)
    (by rw [Finset.sum_coe_sort T (fun ℓ => s (meet pl ℓ m1) * s (meet pl ℓ m2))]
        exact horth m1 m2 hm1.2 hm2.2 h12 hm1.1 hm2.1)
    (by rw [Finset.sum_coe_sort T (fun ℓ => s (meet pl ℓ m1) * s (meet pl ℓ m3))]
        exact horth m1 m3 hm1.2 hm3.2 h13 hm1.1 hm3.1)
    (by rw [Finset.sum_coe_sort T (fun ℓ => s (meet pl ℓ m2) * s (meet pl ℓ m3))]
        exact horth m2 m3 hm2.2 hm3.2 h23 hm2.1 hm3.1)
  rw [Fintype.card_coe] at h4
  obtain ⟨r, hr⟩ := h4
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
  subst hq
  have h8 : 8 * r = 16 * (q * q) + 16 * q + 4 := by rw [hr] at hcardT; nlinarith [hcardT]
  omega

end elation

/-! ### Involutions: general facts -/

section involution

variable {pl : ProjectivePlane P L n}

/-- `σ.toL` is an involution when `σ.toP` is. -/
lemma toL_invol (hn : 1 ≤ n) (σ : Collineation pl) (hσ2 : ∀ x, σ.toP (σ.toP x) = x) (ℓ : L) :
    σ.toL (σ.toL ℓ) = ℓ := by
  apply line_ext pl hn
  intro x
  have h1 := σ.inc_iff (σ.toP x) (σ.toL ℓ)
  have h2 := σ.inc_iff x ℓ
  rw [hσ2] at h1
  exact h1.trans h2

/-- The line through a non-fixed point and its image is fixed. -/
lemma join_fixed [Nonempty L] (σ : Collineation pl) (hσ2 : ∀ x, σ.toP (σ.toP x) = x) {x : P}
    (hx : σ.toP x ≠ x) : σ.toL (join pl x (σ.toP x)) = join pl x (σ.toP x) := by
  have hne : x ≠ σ.toP x := fun h => hx h.symm
  have hsp := join_spec pl hne
  apply eq_join pl hne
  · have := (σ.inc_iff _ _).mpr hsp.2; rwa [hσ2] at this
  · exact (σ.inc_iff _ _).mpr hsp.1

/-- For `n` even, every line carries a fixed point of an involution. -/
lemma exists_fixed_on_line (hn2 : n % 2 = 0) (σ : Collineation pl) (hσ : σ.toP ^ 2 = 1)
    (hσL2 : ∀ ℓ, σ.toL (σ.toL ℓ) = ℓ) (ℓ : L) :
    ∃ x, pl.inc x ℓ ∧ σ.toP x = x := by
  by_cases hℓ : σ.toL ℓ = ℓ
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := σ.card_fixed_on_line_modEq 2 hσ ℓ hℓ
    unfold Nat.ModEq at h
    have hpos : 0 < (σ.fixedPts.filter fun x => pl.inc x ℓ).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hx
    exact ⟨x, hx.2, hx.1⟩
  · have hne : ℓ ≠ σ.toL ℓ := fun h => hℓ h.symm
    obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ := pl.point_on ℓ (σ.toL ℓ) hne
    refine ⟨x, hx1, ?_⟩
    apply huniq
    refine ⟨?_, (σ.inc_iff _ _).mpr hx1⟩
    have := (σ.inc_iff _ _).mpr hx2; rwa [hσL2] at this

/-- **No involutory homology** for `n` even: a fixed point `Q` off a pointwise fixed line `A`,
and no other fixed points, contradicts the parity of the fixed points on a line through `Q`. -/
theorem false_of_homology (hn2 : n % 2 = 0) (σ : Collineation pl) (hσ : σ.toP ^ 2 = 1)
    {A : L} {Q : P} (hQ : σ.toP Q = Q) (hQA : ¬ pl.inc Q A)
    (hA : ∀ x, pl.inc x A → σ.toP x = x) (hcov : ∀ x, σ.toP x = x → pl.inc x A ∨ x = Q) :
    False := by
  have : Nonempty L := ⟨A⟩
  have hpos : 0 < (univ.filter fun x => pl.inc x A).card := by rw [pl.card_on_line]; omega
  obtain ⟨X, hX⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter, mem_univ, true_and] at hX
  have hQX : Q ≠ X := fun h => hQA (h ▸ hX)
  have hsp := join_spec pl hQX
  have hmA : join pl Q X ≠ A := fun h => hQA (h ▸ hsp.1)
  have hmfix := σ.fixed_line_of_fixed_points hQ (hA X hX) hQX hsp.1 hsp.2
  have hset : (σ.fixedPts.filter fun x => pl.inc x (join pl Q X)) = {Q, X} := by
    ext y
    simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hy, hym⟩
      rcases hcov y hy with h | h
      · right; exact point_eq_of_two_lines pl hmA hym h hsp.2 hX
      · left; exact h
    · rintro (rfl | rfl)
      · exact ⟨hQ, hsp.1⟩
      · exact ⟨hA _ hX, hsp.2⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := σ.card_fixed_on_line_modEq 2 hσ _ hmfix
  rw [hset, Finset.card_pair hQX] at h
  unfold Nat.ModEq at h
  omega

end involution

/-! ### The fixed quadrangle case (Baer) -/

section baer

variable {pl : ProjectivePlane P L n}

/-- **Baer case.** If an involution `σ ≠ 1` fixes a quadrangle, every fixed line carries the same
number `K` of fixed points; counting non-fixed points (each on exactly one fixed line) and pairs
of fixed points gives `(n + 1 - K) ((K - 1)² - n) = 0`, so `n` is a square, impossible for
`n ≡ 2 (mod 4)`. -/
theorem false_of_fixed_quadrangle (hn4 : n % 4 = 2) (σ : Collineation pl)
    (hσ2 : ∀ x, σ.toP (σ.toP x) = x) (hne : ∃ x, σ.toP x ≠ x)
    {A B C D : P} (hA : σ.toP A = A) (hB : σ.toP B = B) (hC : σ.toP C = C) (hD : σ.toP D = D)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hABC : ¬ Collinear3 pl A B C) (hABD : ¬ Collinear3 pl A B D)
    (hACD : ¬ Collinear3 pl A C D) (hBCD : ¬ Collinear3 pl B C D) : False := by
  obtain ⟨ℓA, -⟩ := exists_line_through pl A
  have : Nonempty L := ⟨ℓA⟩
  -- `k ℓ = r X` for a fixed point `X` off a fixed line `ℓ`
  have hkr : ∀ X ℓ, σ.toP X = X → σ.toL ℓ = ℓ → ¬ pl.inc X ℓ →
      (σ.fixedPts.filter fun x => pl.inc x ℓ).card
        = (σ.fixedLines.filter fun m => pl.inc X m).card :=
    fun X ℓ hX hℓ h => σ.card_fixed_on_line_eq X hX ℓ hℓ h
  have hside : ∀ {X Y U V : P}, σ.toP X = X → σ.toP Y = Y → σ.toP U = U → σ.toP V = V →
      U ≠ V → ¬ Collinear3 pl X U V → ¬ Collinear3 pl Y U V →
      (σ.fixedLines.filter fun m => pl.inc X m).card
        = (σ.fixedLines.filter fun m => pl.inc Y m).card := by
    intro X Y U V hX hY hU hV hUV hXUV hYUV
    obtain ⟨m, ⟨hUm, hVm⟩, _⟩ := pl.line_through U V hUV
    have hm := σ.fixed_line_of_fixed_points hU hV hUV hUm hVm
    rw [← hkr X m hX hm (fun h => hXUV ⟨m, h, hUm, hVm⟩),
      hkr Y m hY hm (fun h => hYUV ⟨m, h, hUm, hVm⟩)]
  obtain ⟨K, hKdef⟩ : ∃ K, (σ.fixedLines.filter fun m => pl.inc A m).card = K := ⟨_, rfl⟩
  have hrB := hside hB hA hC hD hCD hBCD hACD
  have hrC := hside hC hA hB hD hBD (fun h => hBCD h.swap12) hABD
  -- every fixed line carries `K` fixed points
  have hK : ∀ ℓ, σ.toL ℓ = ℓ → (σ.fixedPts.filter fun x => pl.inc x ℓ).card = K := by
    intro ℓ hℓ
    by_cases hAℓ : pl.inc A ℓ
    · by_cases hBℓ : pl.inc B ℓ
      · by_cases hCℓ : pl.inc C ℓ
        · exact absurd ⟨ℓ, hAℓ, hBℓ, hCℓ⟩ hABC
        · rw [hkr C ℓ hC hℓ hCℓ, hrC, hKdef]
      · rw [hkr B ℓ hB hℓ hBℓ, hrB, hKdef]
    · rw [hkr A ℓ hA hℓ hAℓ, hKdef]
  -- `K ≤ n + 1`
  obtain ⟨mAB, ⟨hAm, hBm⟩, _⟩ := pl.line_through A B hAB
  have hKle : K ≤ n + 1 := by
    rw [← hK mAB (σ.fixed_line_of_fixed_points hA hB hAB hAm hBm), ← pl.card_on_line mAB]
    exact Finset.card_le_card (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)
  -- each non-fixed point lies on exactly one fixed line
  have hcnt1 : (univ.filter fun x => ¬ σ.toP x = x).card * 1
      = σ.fixedLines.card * (n + 1 - K) := by
    apply Finset.card_mul_eq_card_mul (fun x ℓ => pl.inc x ℓ)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have hne' : x ≠ σ.toP x := fun h => hx h.symm
      rw [Finset.card_eq_one]
      refine ⟨join pl x (σ.toP x), ?_⟩
      ext ℓ
      simp only [Finset.bipartiteAbove, mem_filter, Collineation.fixedLines, mem_univ, true_and,
        mem_singleton]
      constructor
      · rintro ⟨hℓ, hxℓ⟩
        by_contra hneq
        exact hx (σ.fixed_point_of_fixed_lines hℓ (join_fixed σ hσ2 hx) hneq hxℓ
          (join_spec pl hne').1)
      · rintro rfl
        exact ⟨join_fixed σ hσ2 hx, (join_spec pl hne').1⟩
    · intro ℓ hℓ
      simp only [Collineation.fixedLines, mem_filter, mem_univ, true_and] at hℓ
      have h1 := Finset.card_filter_add_card_filter_not (s := univ.filter fun x => pl.inc x ℓ)
        (fun x => σ.toP x = x)
      rw [pl.card_on_line] at h1
      have e1 : ((univ.filter fun x => pl.inc x ℓ).filter fun x => σ.toP x = x)
          = σ.fixedPts.filter fun x => pl.inc x ℓ := by
        ext x; simp [Collineation.fixedPts, and_comm]
      have e2 : (univ.filter fun x => ¬ σ.toP x = x).bipartiteBelow (fun x ℓ => pl.inc x ℓ) ℓ
          = ((univ.filter fun x => pl.inc x ℓ).filter fun x => ¬ σ.toP x = x) := by
        ext x; simp [Finset.bipartiteBelow, and_comm]
      rw [e2]
      rw [e1, hK ℓ hℓ] at h1
      omega
  -- each pair of distinct fixed points lies on exactly one fixed line
  have hcnt2 : σ.fixedPts.offDiag.card * 1 = σ.fixedLines.card * (K * K - K) := by
    apply Finset.card_mul_eq_card_mul (fun (p : P × P) ℓ => pl.inc p.1 ℓ ∧ pl.inc p.2 ℓ)
    · rintro ⟨x, y⟩ hp
      simp only [mem_offDiag, Collineation.fixedPts, mem_filter, mem_univ, true_and] at hp
      rw [Finset.card_eq_one]
      obtain ⟨m, ⟨hxm, hym⟩, huniq⟩ := pl.line_through x y hp.2.2
      refine ⟨m, ?_⟩
      ext ℓ
      simp only [Finset.bipartiteAbove, mem_filter, Collineation.fixedLines, mem_univ, true_and,
        mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact huniq ℓ h
      · rintro rfl; exact ⟨σ.fixed_line_of_fixed_points hp.1 hp.2.1 hp.2.2 hxm hym, hxm, hym⟩
    · intro ℓ hℓ
      simp only [Collineation.fixedLines, mem_filter, mem_univ, true_and] at hℓ
      have e : σ.fixedPts.offDiag.bipartiteBelow
          (fun (p : P × P) ℓ => pl.inc p.1 ℓ ∧ pl.inc p.2 ℓ) ℓ
          = (σ.fixedPts.filter fun x => pl.inc x ℓ).offDiag := by
        ext ⟨x, y⟩
        simp only [Finset.bipartiteBelow, mem_filter, mem_offDiag]
        tauto
      rw [e, Finset.offDiag_card, hK ℓ hℓ]
  -- the numbers
  have hcnt0 := Finset.card_filter_add_card_filter_not (s := (univ : Finset P))
    (fun x => σ.toP x = x)
  rw [card_univ, pl.card_points] at hcnt0
  have hFdef : (univ.filter fun x => σ.toP x = x).card = σ.fixedPts.card := rfl
  rw [hFdef] at hcnt0
  have hFL := σ.card_fixedPts_eq_card_fixedLines (by omega)
  rw [Finset.offDiag_card, ← hFL] at hcnt2
  rw [← hFL] at hcnt1
  have hF4 : 4 ≤ σ.fixedPts.card := by
    have hsub : ({A, B, C, D} : Finset P) ⊆ σ.fixedPts := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hAB, hAC, hAD]),
      Finset.card_insert_of_notMem (by simp [hBC, hBD]),
      Finset.card_pair hCD] at this
    exact this
  obtain ⟨F, hF⟩ : ∃ F, σ.fixedPts.card = F := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, (univ.filter fun x => ¬ σ.toP x = x).card = N := ⟨_, rfl⟩
  rw [hF] at hcnt0 hcnt1 hcnt2 hF4
  rw [hN] at hcnt0 hcnt1
  have hFF : F ≤ F * F := Nat.le_mul_of_pos_left F (by omega)
  have hKK : K ≤ K * K := by rcases Nat.eq_zero_or_pos K with h | h <;> [simp [h]; exact Nat.le_mul_of_pos_left K h]
  have z0 : (F : ℤ) + N = n ^ 2 + n + 1 := by exact_mod_cast hcnt0
  have z1 : (N : ℤ) = F * ((n : ℤ) + 1 - K) := by
    have := hcnt1; rw [mul_one] at this
    rw [this]; push_cast [hKle]; ring
  have z2 : (F : ℤ) * F - F = F * ((K : ℤ) * K - K) := by
    have := hcnt2; rw [mul_one] at this
    have h' : ((F * F - F : ℕ) : ℤ) = ((F * (K * K - K) : ℕ) : ℤ) := by rw [this]
    push_cast [hFF, hKK] at h'
    linarith
  have hFK : (F : ℤ) = K * K - K + 1 := by
    have hF0 : (F : ℤ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
    have : (F : ℤ) * (F - (K * K - K + 1)) = 0 := by linear_combination z2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hF0
    · linarith
  have key : ((n : ℤ) + 1 - K) * (((K : ℤ) - 1) ^ 2 - n) = 0 := by
    linear_combination z0 - z1 - ((n : ℤ) + 2 - K) * hFK
  rcases mul_eq_zero.mp key with h | h
  · -- `K = n + 1`: every point is fixed
    have hN0 : N = 0 := by
      have : (N : ℤ) = 0 := by rw [z1]; rw [h]; ring
      exact_mod_cast this
    obtain ⟨x, hx⟩ := hne
    have : x ∈ univ.filter fun x => ¬ σ.toP x = x := by simp [hx]
    have hempty : (univ.filter fun x => ¬ σ.toP x = x) = ∅ :=
      Finset.card_eq_zero.mp (by rw [hN]; exact hN0)
    rw [hempty] at this
    simp at this
  · -- `n` is a square
    rcases Int.even_or_odd ((K : ℤ) - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h' : (n : ℤ) = 4 * (t * t) := by rw [ht] at h; linear_combination -h
      generalize t * t = w at h'
      omega
    · have h' : (n : ℤ) = 4 * (t * t) + 4 * t + 1 := by rw [ht] at h; linear_combination -h
      generalize t * t = w at h'
      omega

end baer

/-! ### The theorem -/

section main

variable {pl : ProjectivePlane P L n}

/-- **Hughes (1957).** A projective plane of order `n ≡ 2 (mod 4)`, `n > 2`, has no collineation
of order `2`. -/
theorem no_involution (hn4 : n % 4 = 2) (hn : 2 < n) (σ : Collineation pl)
    (hσ : σ.toP ^ 2 = 1) : σ.toP = 1 := by
  have hσ2 : ∀ x, σ.toP (σ.toP x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm P => g x) hσ
    simpa [pow_two, Equiv.Perm.mul_apply] using this
  have hσL2 := toL_invol (by omega) σ hσ2
  by_contra hne1
  obtain ⟨x0, hx0⟩ : ∃ x, σ.toP x ≠ x := by
    by_contra h
    push Not at h
    exact hne1 (Equiv.ext h)
  have : Nonempty P := ⟨x0⟩
  obtain ⟨ℓ0, hx0ℓ0⟩ := exists_line_through pl x0
  have : Nonempty L := ⟨ℓ0⟩
  have hfl := exists_fixed_on_line (by omega) σ hσ hσL2
  by_cases hq : NoFixedQuad σ
  · -- at least two fixed points
    have hF2 : 2 ≤ σ.fixedPts.card := by
      obtain ⟨x, hxℓ0, hx⟩ := hfl ℓ0
      obtain ⟨y, hyℓ0, hyx, -⟩ := exists_point_on_ne pl (by omega) ℓ0 x x
      obtain ⟨ℓ, hyℓ, hℓ0, -⟩ := exists_line_through_ne pl (by omega) y ℓ0 ℓ0
      obtain ⟨z, hzℓ, hz⟩ := hfl ℓ
      have hzx : z ≠ x := fun h =>
        hℓ0 (line_eq_of_two_points pl (Ne.symm hyx) (h ▸ hzℓ) hyℓ hxℓ0 hyℓ0)
      exact Finset.one_lt_card.mpr ⟨z, by simpa [Collineation.fixedPts] using hz, x,
        by simpa [Collineation.fixedPts] using hx, hzx⟩
    obtain ⟨A0, Q, hmQ⟩ := exists_line_point σ hq hF2
    -- every point of `A0` is fixed
    have hA0 : ∀ X, pl.inc X A0 → σ.toP X = X := by
      intro X hX
      by_cases hXQ : X = Q
      · obtain ⟨ℓ, hXℓ, hℓA, -⟩ := exists_line_through_ne pl (by omega) X A0 A0
        obtain ⟨y, hyℓ, hy⟩ := hfl ℓ
        rcases hmQ y hy with h | h
        · rwa [point_eq_of_two_lines pl hℓA hyℓ h hXℓ hX] at hy
        · rw [hXQ, ← h]; exact hy
      · obtain ⟨ℓ, hXℓ, hℓA, hℓQ⟩ := exists_line_through_ne pl (by omega) X A0 (join pl X Q)
        obtain ⟨y, hyℓ, hy⟩ := hfl ℓ
        rcases hmQ y hy with h | h
        · rwa [point_eq_of_two_lines pl hℓA hyℓ h hXℓ hX] at hy
        · exact absurd (eq_join pl hXQ hXℓ (h ▸ hyℓ)) hℓQ
    by_cases hoff : ∃ x, σ.toP x = x ∧ ¬ pl.inc x A0
    · -- homology
      obtain ⟨x, hx, hxA⟩ := hoff
      have hxQ : x = Q := (hmQ x hx).resolve_left hxA
      subst hxQ
      exact false_of_homology (by omega) σ hσ hx hxA hA0 hmQ
    · -- elation: find the centre
      push Not at hoff
      have hfix : ∀ x, σ.toP x = x ↔ pl.inc x A0 := fun x => ⟨hoff x, hA0 x⟩
      have hx0A : ¬ pl.inc x0 A0 := fun h => hx0 (hA0 x0 h)
      have hc := join_fixed σ hσ2 hx0
      have hx0c := (join_spec pl (fun h => hx0 h.symm)).1
      have hcA : join pl x0 (σ.toP x0) ≠ A0 := fun h => hx0A (h ▸ hx0c)
      have hC := meet_spec pl hcA
      have hlines : ∀ ℓ, pl.inc (meet pl (join pl x0 (σ.toP x0)) A0) ℓ → σ.toL ℓ = ℓ := by
        intro ℓ hCℓ
        by_cases hℓA : ℓ = A0
        · rw [hℓA] at hCℓ ⊢
          obtain ⟨y, hyA, hyC, -⟩ := exists_point_on_ne pl (by omega) A0
            (meet pl (join pl x0 (σ.toP x0)) A0) (meet pl (join pl x0 (σ.toP x0)) A0)
          exact σ.fixed_line_of_fixed_points (hA0 _ hCℓ) (hA0 y hyA) (Ne.symm hyC) hCℓ hyA
        by_cases hℓc : ℓ = join pl x0 (σ.toP x0)
        · rw [hℓc]; exact hc
        obtain ⟨y, hyℓ, hyC, -⟩ := exists_point_on_ne pl (by omega) ℓ
          (meet pl (join pl x0 (σ.toP x0)) A0) (meet pl (join pl x0 (σ.toP x0)) A0)
        have hyA : ¬ pl.inc y A0 := fun h => hyC (point_eq_of_two_lines pl hℓA hyℓ h hCℓ hC.2)
        have hy : σ.toP y ≠ y := fun h => hyA ((hfix y).mp h)
        have hd := join_fixed σ hσ2 hy
        have hyd := (join_spec pl (fun h => hy h.symm)).1
        have hdc : join pl y (σ.toP y) ≠ join pl x0 (σ.toP x0) := by
          intro h
          exact hyC (point_eq_of_two_lines pl hℓc hyℓ (h ▸ hyd) hCℓ hC.1)
        have hCd : pl.inc (meet pl (join pl x0 (σ.toP x0)) A0) (join pl y (σ.toP y)) := by
          obtain ⟨z, ⟨hzd, hzc⟩, -⟩ := pl.point_on _ _ hdc
          have hz := σ.fixed_point_of_fixed_lines hd hc hdc hzd hzc
          have : z = meet pl (join pl x0 (σ.toP x0)) A0 := eq_meet pl hcA hzc ((hfix z).mp hz)
          rw [← this]; exact hzd
        have : ℓ = join pl y (σ.toP y) := line_eq_of_two_points pl (Ne.symm hyC) hCℓ hyℓ hCd hyd
        rw [this]; exact hd
      exact false_of_elation hn4 hn σ hσ2 hσL2 hC.2 hfix hlines
  · -- a fixed quadrangle
    simp only [NoFixedQuad, not_forall, not_or] at hq
    obtain ⟨A, B, C, D, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD, h1, h2, h3, h4⟩ := hq
    exact false_of_fixed_quadrangle hn4 σ hσ2 ⟨x0, hx0⟩ hA hB hC hD hAB hAC hAD hBC hBD hCD
      h1 h2 h3 h4

/-- A projective plane of order `18` has no collineation of order `2`. -/
theorem no_involution_18 (pl : ProjectivePlane P L 18) (σ : Collineation pl)
    (hσ : σ.toP ^ 2 = 1) : σ.toP = 1 :=
  no_involution (by norm_num) (by norm_num) σ hσ

end main

end Involution

end Plane18
