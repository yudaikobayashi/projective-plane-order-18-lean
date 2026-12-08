import Plane18.Partial.Order5.Cois

/-!
# Order-5 collineations: Lemma `o5cois` in general

Paper `plane18-collineation-groups/paper/main.tex`, Lemma `o5cois` (working notes
`code18/theory/bdiscV/NOTES.md`, claim 2).

`V = 𝔽₃^X` with the standard dot product, `W ≤ V`, `Y = W ∩ W^⊥`, `k = dim Y`,
`N = W / Y`, `P = W^⊥ / Y`. A basis of `N` (resp. `P`) is represented by a family `z` in `W`
(resp. `p` in `W^⊥`) spanning `W` (resp. `W^⊥`) modulo `Y` and independent modulo `W^⊥`
(resp. `W`), i.e. modulo `Y`.

* `Cois.orth_orth` : `W^⊥⊥ = W`.
* `Cois.det_gram_ne_zero_mod` : the Gram determinant of a basis of `U` modulo `U ∩ U^⊥` is
  non-zero (the induced form on `U / (U ∩ U^⊥)` is non-degenerate).
* `Cois.hyperbolic_gen` : `|X| = r + s + 2k` and `(-1)^k det(Gram z) det(Gram p)` is a square.
  (Proof: a basis `y` of `Y`, vectors `w` with `yᵢ · wⱼ = δᵢⱼ`, `w ⟂ z, p`, `wᵢ · wⱼ = 0`;
  the family `z, p, y + 2w, y - 2w` has Gram matrix `diag(Gram z, Gram p, I_k, -I_k)`.)
* `Cois.disc_eq` : over `𝔽₃`, `det(Gram z) = (-1)^k det(Gram p)`, i.e. `disc N = (-1)^k disc P`.
* `Cois.o5cois` : for `W = B(1^⊥)` and a basis `x` of `1^⊥` modulo the radical of
  `G|_{1^⊥}` (`r` vectors): `|X| = r + dim P + 2k` and
  `det(xᵢᵀ G xⱼ) = (-1)^k det(Gram p)` (the induced form of `G|_{1^⊥}` is `N`, by
  `Cois.transfer`).
-/

open Finset Module Matrix

namespace Plane18
namespace Order5
namespace Cois

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma orth_orth (W : Submodule (ZMod 3) (X → ZMod 3)) :
    dot3.orthogonal (dot3.orthogonal W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    show dot3 v w = 0
    rw [dot3_apply, dotProduct_comm]
    exact orth_dot hw hv
  · have h1 := finrank_add_finrank_orth W
    have h2 := finrank_add_finrank_orth (dot3.orthogonal W)
    omega

/-- If `U = span q ⊔ Y`, `bY` a basis of `Y`, and `v` is orthogonal to all `q i` and all
`bY j`, then `v ∈ U^⊥`. -/
lemma mem_orth_of_dot_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U Y : Submodule (ZMod 3) (X → ZMod 3)) (q : ι → X → ZMod 3)
    (hU : Submodule.span (ZMod 3) (Set.range q) ⊔ Y = U) (bY : Basis κ (ZMod 3) Y)
    (v : X → ZMod 3) (hq : ∀ i, q i ⬝ᵥ v = 0) (hy : ∀ j, (bY j : X → ZMod 3) ⬝ᵥ v = 0) :
    v ∈ dot3.orthogonal U := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  show dot3 n v = 0
  rw [dot3_apply]
  rw [← hU] at hn
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
  have hav : a ⬝ᵥ v = 0 := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp ha
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [smul_dotProduct, hq l, smul_zero]
  have hbv : b ⬝ᵥ v = 0 := by
    have hb' := congrArg Subtype.val (bY.sum_repr ⟨b, hb⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hb'
    rw [← hb', sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_dotProduct, hy j, smul_zero]
  rw [add_dotProduct, hav, hbv, add_zero]

/-- The Gram determinant of a basis of `U` modulo `U ∩ U^⊥` is non-zero. -/
theorem det_gram_ne_zero_mod (U : Submodule (ZMod 3) (X → ZMod 3)) {r : ℕ}
    (z : Fin r → X → ZMod 3) (hzU : ∀ i, z i ∈ U)
    (hspan : Submodule.span (ZMod 3) (Set.range z) ⊔ (U ⊓ dot3.orthogonal U) = U)
    (hind : ∀ c : Fin r → ZMod 3, (∑ i, c i • z i) ∈ dot3.orthogonal U → c = 0) :
    (Mod3.gram dot3 z).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set v := ∑ j, c j • z j with hv
  have hvU : v ∈ U := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hzU j)
  have hzv : ∀ i, z i ⬝ᵥ v = 0 := by
    intro i
    have := congrFun hc i
    rw [Matrix.mulVec, Pi.zero_apply, dotProduct] at this
    simp only [Mod3.gram, Matrix.of_apply, dot3_apply] at this
    rw [hv, dotProduct_sum, ← this]
    exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]
  apply hc0
  apply hind c
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  show dot3 n v = 0
  rw [dot3_apply]
  rw [← hspan] at hn
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
  have hav : a ⬝ᵥ v = 0 := by
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp ha
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [smul_dotProduct, hzv l, smul_zero]
  have hbv : b ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]
    exact orth_dot hvU (Submodule.mem_inf.mp hb).2
  rw [add_dotProduct, hav, hbv, add_zero]

set_option maxHeartbeats 1600000 in
/-- Lemma `o5cois`, general form: `|X| = r + s + 2k` and `(-1)^k det(Gram z) det(Gram p)` is
a square. -/
theorem hyperbolic_gen (W : Submodule (ZMod 3) (X → ZMod 3)) {r s : ℕ}
    (z : Fin r → X → ZMod 3) (hzW : ∀ i, z i ∈ W)
    (hspanz : Submodule.span (ZMod 3) (Set.range z) ⊔ (W ⊓ dot3.orthogonal W) = W)
    (hindz : ∀ c : Fin r → ZMod 3, (∑ i, c i • z i) ∈ dot3.orthogonal W → c = 0)
    (p : Fin s → X → ZMod 3) (hpW : ∀ i, p i ∈ dot3.orthogonal W)
    (hspanp : Submodule.span (ZMod 3) (Set.range p) ⊔ (W ⊓ dot3.orthogonal W) =
      dot3.orthogonal W)
    (hindp : ∀ c : Fin s → ZMod 3, (∑ i, c i • p i) ∈ W → c = 0) :
    Fintype.card X = r + s + 2 * finrank (ZMod 3) ↥(W ⊓ dot3.orthogonal W) ∧
      IsSquare ((-1) ^ finrank (ZMod 3) ↥(W ⊓ dot3.orthogonal W) *
        (Mod3.gram dot3 z).det * (Mod3.gram dot3 p).det) := by
  set Wp := dot3.orthogonal W with hWp
  set Y := W ⊓ Wp with hY
  set k := finrank (ZMod 3) Y with hk
  have hW : finrank (ZMod 3) W = r + k :=
    finrank_eq_of_basis_mod W Y z hspanz fun c hc => hindz c (Submodule.mem_inf.mp hc).2
  have hWp' : finrank (ZMod 3) Wp = s + k :=
    finrank_eq_of_basis_mod Wp Y p hspanp fun c hc => hindp c (Submodule.mem_inf.mp hc).1
  have hcard : Fintype.card X = r + s + 2 * k := by
    have := finrank_add_finrank_orth W
    rw [hW] at this
    rw [← this, ← hWp, hWp']
    ring
  refine ⟨hcard, ?_⟩
  let bY := Module.finBasis (ZMod 3) Y
  let y : Fin k → X → ZMod 3 := fun i => (bY i : X → ZMod 3)
  have hyW : ∀ i, y i ∈ W := fun i => (Submodule.mem_inf.mp (bY i).property).1
  have hyWp : ∀ i, y i ∈ Wp := fun i => (Submodule.mem_inf.mp (bY i).property).2
  have hyy : ∀ i j, y i ⬝ᵥ y j = 0 := fun i j => orth_dot (hyW i) (hyWp j)
  have hzy : ∀ l j, z l ⬝ᵥ y j = 0 := fun l j => orth_dot (hzW l) (hyWp j)
  have hyz : ∀ j l, y j ⬝ᵥ z l = 0 := fun j l => by rw [dotProduct_comm]; exact hzy l j
  have hyp : ∀ j l, y j ⬝ᵥ p l = 0 := fun j l => orth_dot (hyW j) (hpW l)
  have hpy : ∀ l j, p l ⬝ᵥ y j = 0 := fun l j => by rw [dotProduct_comm]; exact hyp j l
  have hzp : ∀ l m, z l ⬝ᵥ p m = 0 := fun l m => orth_dot (hzW l) (hpW m)
  have hpz : ∀ m l, p m ⬝ᵥ z l = 0 := fun m l => by rw [dotProduct_comm]; exact hzp l m
  -- the map `T v = (y · v, z · v, p · v)` is onto
  let v0 : Fin k ⊕ (Fin r ⊕ Fin s) → X → ZMod 3 := Sum.elim y (Sum.elim z p)
  let T : (X → ZMod 3) →ₗ[ZMod 3] (Fin k ⊕ (Fin r ⊕ Fin s) → ZMod 3) :=
    Matrix.mulVecLin (Matrix.of fun s x => v0 s x)
  have hT : ∀ v s, T v s = v0 s ⬝ᵥ v := fun v s => rfl
  have hkerT : LinearMap.ker T ≤ Y := by
    intro v hv
    have hv0 : ∀ s, v0 s ⬝ᵥ v = 0 := fun s => by
      rw [← hT]; exact congrFun (LinearMap.mem_ker.mp hv) s
    have hy0 : ∀ j, (bY j : X → ZMod 3) ⬝ᵥ v = 0 := fun j => hv0 (Sum.inl j)
    have h1 : v ∈ Wp :=
      mem_orth_of_dot_zero W Y z hspanz bY v (fun l => hv0 (Sum.inr (Sum.inl l))) hy0
    have h2 : v ∈ dot3.orthogonal Wp :=
      mem_orth_of_dot_zero Wp Y p hspanp bY v (fun l => hv0 (Sum.inr (Sum.inr l))) hy0
    rw [hWp, orth_orth] at h2
    exact Submodule.mem_inf.mpr ⟨h2, h1⟩
  have hTsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := Submodule.finrank_mono hkerT
    have h3 : finrank (ZMod 3) (LinearMap.range T) ≤ k + (r + s) := by
      have := Submodule.finrank_le (LinearMap.range T)
      rwa [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin] at this
    rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    rw [finrank_fintype_fun_eq_card] at h1
    omega
  choose w' hw' using fun i : Fin k => hTsurj (Pi.single (Sum.inl i) 1)
  have hyw' : ∀ j i, y j ⬝ᵥ w' i = if j = i then 1 else 0 := by
    intro j i
    have := congrFun (hw' i) (Sum.inl j)
    rw [hT] at this
    simpa [v0, Pi.single_apply] using this
  have hzw' : ∀ l i, z l ⬝ᵥ w' i = 0 := by
    intro l i
    have := congrFun (hw' i) (Sum.inr (Sum.inl l))
    rw [hT] at this
    simpa [v0, Pi.single_apply] using this
  have hpw' : ∀ l i, p l ⬝ᵥ w' i = 0 := by
    intro l i
    have := congrFun (hw' i) (Sum.inr (Sum.inr l))
    rw [hT] at this
    simpa [v0, Pi.single_apply] using this
  let w : Fin k → X → ZMod 3 := fun i => w' i + ∑ j, (w' i ⬝ᵥ w' j) • y j
  have hyw : ∀ j i, y j ⬝ᵥ w i = if j = i then 1 else 0 := by
    intro j i
    simp [w, dotProduct_add, dotProduct_sum, dotProduct_smul, hyy, hyw']
  have hwy : ∀ i j, w i ⬝ᵥ y j = if j = i then 1 else 0 := by
    intro i j; rw [dotProduct_comm]; exact hyw j i
  have hzw : ∀ l i, z l ⬝ᵥ w i = 0 := by
    intro l i
    simp [w, dotProduct_add, dotProduct_sum, dotProduct_smul, hzy, hzw']
  have hwz : ∀ i l, w i ⬝ᵥ z l = 0 := by
    intro i l; rw [dotProduct_comm]; exact hzw l i
  have hpw : ∀ l i, p l ⬝ᵥ w i = 0 := by
    intro l i
    simp [w, dotProduct_add, dotProduct_sum, dotProduct_smul, hpy, hpw']
  have hwp : ∀ i l, w i ⬝ᵥ p l = 0 := by
    intro i l; rw [dotProduct_comm]; exact hpw l i
  have hww : ∀ i j, w i ⬝ᵥ w j = 0 := by
    intro i j
    have hw'y : ∀ a b, w' a ⬝ᵥ y b = if b = a then 1 else 0 := by
      intro a b; rw [dotProduct_comm]; exact hyw' b a
    simp only [w, dotProduct_add, add_dotProduct, dotProduct_sum, sum_dotProduct,
      dotProduct_smul, smul_dotProduct, hyy, hw'y, hyw', smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [dotProduct_comm (w' j) (w' i)]
    have h3 : (3 : ZMod 3) = 0 := rfl
    linear_combination (w' i ⬝ᵥ w' j) * h3
  -- the family `z, p, y + 2w, y - 2w`
  let u : Fin r ⊕ (Fin s ⊕ (Fin k ⊕ Fin k)) → X → ZMod 3 :=
    Sum.elim z (Sum.elim p
      (Sum.elim (fun i => y i + (2 : ZMod 3) • w i) (fun i => y i - (2 : ZMod 3) • w i)))
  have hG : Mod3.gram dot3 u =
      Matrix.fromBlocks (Mod3.gram dot3 z) 0 0
        (Matrix.fromBlocks (Mod3.gram dot3 p) 0 0 (Matrix.fromBlocks 1 0 0 (-1))) := by
    have h41 : (2 : ZMod 3) + 2 = 1 := rfl
    have h42 : -(2 : ZMod 3) + 2 = 0 := rfl
    have h43 : (2 : ZMod 3) + -2 = 0 := rfl
    have h44 : -(2 : ZMod 3) + -2 = -1 := rfl
    ext a b
    rcases a with l | m | i | i <;> rcases b with l' | m' | j | j <;>
      simp [Mod3.gram, u, dot3_apply, dotProduct_add, add_dotProduct, dotProduct_sub,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, hyy, hzy, hyz, hzw, hwz, hyw, hwy, hww,
        hzp, hpz, hyp, hpy, hpw, hwp, Matrix.one_apply] <;>
      (try split_ifs) <;> simp_all [h41, h42, h43, h44, ← sub_eq_add_neg]
  have hdet : (Mod3.gram dot3 u).det =
      (-1) ^ k * (Mod3.gram dot3 z).det * (Mod3.gram dot3 p).det := by
    rw [hG, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_neg, Matrix.det_one,
      Fintype.card_fin, one_mul, mul_one]
    ring
  have hsq : IsSquare (Mod3.gram dot3 u).det := by
    have e : X ≃ Fin r ⊕ (Fin s ⊕ (Fin k ⊕ Fin k)) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_sum, hcard]; ring)
    exact Mod3.det_gram_isSquare e dot3 LinearMap.id (fun v w => dot3_apply v w) u
  rwa [hdet] at hsq

lemma zmod3_sq_eq_one {a : ZMod 3} (h : a ≠ 0) : a * a = 1 := by
  revert a; decide

/-- `disc N = (-1)^k disc P` over `𝔽₃` (with `27 = r + s + 2k` for `|X| = 27`). -/
theorem disc_eq (W : Submodule (ZMod 3) (X → ZMod 3)) {r s : ℕ}
    (z : Fin r → X → ZMod 3) (hzW : ∀ i, z i ∈ W)
    (hspanz : Submodule.span (ZMod 3) (Set.range z) ⊔ (W ⊓ dot3.orthogonal W) = W)
    (hindz : ∀ c : Fin r → ZMod 3, (∑ i, c i • z i) ∈ dot3.orthogonal W → c = 0)
    (p : Fin s → X → ZMod 3) (hpW : ∀ i, p i ∈ dot3.orthogonal W)
    (hspanp : Submodule.span (ZMod 3) (Set.range p) ⊔ (W ⊓ dot3.orthogonal W) =
      dot3.orthogonal W)
    (hindp : ∀ c : Fin s → ZMod 3, (∑ i, c i • p i) ∈ W → c = 0) :
    Fintype.card X = r + s + 2 * finrank (ZMod 3) ↥(W ⊓ dot3.orthogonal W) ∧
      (Mod3.gram dot3 z).det =
        (-1) ^ finrank (ZMod 3) ↥(W ⊓ dot3.orthogonal W) * (Mod3.gram dot3 p).det := by
  obtain ⟨hc, hsq⟩ := hyperbolic_gen W z hzW hspanz hindz p hpW hspanp hindp
  refine ⟨hc, ?_⟩
  set e : ZMod 3 := (-1) ^ finrank (ZMod 3) ↥(W ⊓ dot3.orthogonal W)
  have hz0 := det_gram_ne_zero_mod W z hzW hspanz hindz
  have hp0 : (Mod3.gram dot3 p).det ≠ 0 := by
    have hpp : dot3.orthogonal W ⊓ dot3.orthogonal (dot3.orthogonal W) =
        W ⊓ dot3.orthogonal W := by
      rw [orth_orth, inf_comm]
    refine det_gram_ne_zero_mod (dot3.orthogonal W) p hpW (by rw [hpp]; exact hspanp) ?_
    intro c hc
    rw [orth_orth] at hc
    exact hindp c hc
  have he0 : e ≠ 0 := pow_ne_zero _ (by decide)
  have h1 : e * (Mod3.gram dot3 z).det * (Mod3.gram dot3 p).det = 1 :=
    Mod3.eq_one_of_isSquare_ne_zero hsq (mul_ne_zero (mul_ne_zero he0 hz0) hp0)
  have h2 := zmod3_sq_eq_one hp0
  have h3 := zmod3_sq_eq_one he0
  linear_combination (e * (Mod3.gram dot3 p).det) * h1 -
    (Mod3.gram dot3 z).det * e * e * h2 - (Mod3.gram dot3 z).det * h3

/-! ### Lemma `o5cois` for `W = B(1^⊥)` -/

variable {E L0 : Type*} [Fintype E] [DecidableEq E] [Fintype L0]

/-- Lemma `o5cois`: if `x` (`m = r` vectors) is a basis of `1^⊥` modulo the radical of
`G|_{1^⊥}` and `p` a basis of `P = W^⊥ / Y`, then `|X| = r + dim P + 2k` and
`disc G|_{1^⊥} = (-1)^k disc P`. -/
theorem o5cois (f : E → L0 → Fin 3) (B : X → E → ℕ) (hL : Fintype.card L0 = 13)
    (hF2 : ∀ e e', e ≠ e' → agree f e e' + ∑ x, B x e * B x e' = 5)
    (hdiag : ∀ e, ∑ x, B x e * B x e = 10) {m : ℕ} (x : Fin m → Mod3.onePerp E)
    (hspan : Submodule.span (ZMod 3) (Set.range x) ⊔ LinearMap.ker (Mod3.form B) = ⊤)
    (hind : ∀ c : Fin m → ZMod 3, (∑ i, c i • x i) ∈ LinearMap.ker (Mod3.form B) → c = 0)
    {s : ℕ} (p : Fin s → X → ZMod 3) (hpW : ∀ i, p i ∈ dot3.orthogonal (Wsp B))
    (hspanp : Submodule.span (ZMod 3) (Set.range p) ⊔ (Wsp B ⊓ dot3.orthogonal (Wsp B)) =
      dot3.orthogonal (Wsp B))
    (hindp : ∀ c : Fin s → ZMod 3, (∑ i, c i • p i) ∈ Wsp B → c = 0) :
    Fintype.card X = m + s + 2 * finrank (ZMod 3) ↥(Wsp B ⊓ dot3.orthogonal (Wsp B)) ∧
      (Mod3.gram (Mod3.form B) x).det =
        (-1) ^ finrank (ZMod 3) ↥(Wsp B ⊓ dot3.orthogonal (Wsp B)) *
          (Mod3.gram dot3 p).det := by
  obtain ⟨h1, h2, h3⟩ := transfer f B hL hF2 hdiag x hspan hind
  rw [← h3]
  exact disc_eq (Wsp B) (psi B ∘ x) (fun i => psi_mem B (x i)) h1 h2 p hpW hspanp hindp

end Cois

end Order5
end Plane18
