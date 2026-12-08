import Mathlib

/-!
# No Mendelsohn triple system of order 6, and the structure of semisymmetric quasigroups with (I1)

Used to exclude a collineation of order `3` of type F1 (it fixes exactly one flag) in a plane of
order `18` (`theory/o3F1TD/NOTES.md` §7 of the working notes): if two orbits are "joined", the
3-net of the orbit should give an idempotent-free semisymmetric quasigroup `L` of order `18`
with the identity (I1) `x·(y·y) = (x·x)·y`, and such an `L` does not exist. The step
"joined ⇒ (I1)" is **not** proved (neither here nor in the notes).

* `IsSemisymm m` : `x·(y·x) = y`; `IsIdem m` : `x·x = x`. A semisymmetric operation is a
  quasigroup operation (`left_cancel`, `right_cancel`, `rot`; on a finite set the translations are
  then bijective).
* `MTS α` : a Mendelsohn triple system (cyclic triples, every ordered pair of distinct points in
  exactly one), `nonempty_mts_iff` : `MTS(α)` exists iff `α` carries an idempotent semisymmetric
  operation. Downstream only the quasigroup form is used.
* **`no_idem_semisymm_of_card_six`** : no idempotent semisymmetric operation on a set with
  `6` elements; `no_mts_of_card_six` : no `MTS(6)` (Mendelsohn 1971). The finite part is a
  backtracking search over the `6 × 6` table (`search`, `27 931` nodes), run by `native_decide`
  (`search_six`); its completeness (`search_of_prefixes`, `consistent_take`) is proved.
* **I1 lemma** (no finiteness needed): for `m` semisymmetric with `x·x ≠ x` and (I1), the square
  map `f x = x·x` satisfies `f³ = id` (`sqr_sqr_sqr`) and has no fixed point; its orbits `Q`
  carry the idempotent semisymmetric operation `qmul` induced by `m` (`qmul_idem`,
  `qmul_semisymm`), and `E : Q × ℤ/3 ≃ α`, `E (i, s) = fˢ (rep i)` (`E_add_one`) satisfies
  `E (i,s) · E (j,u) = E (q(i,j), c(i,j) − s − u)` (`E_mul`). Bundled: `i1_structure`.
* **`no_i1_of_card_18`** : no such `L` of order `18` (its `Q` would have order `6`).

Not formalised: the converse of the I1 lemma (this form implies (I1)), the rotation invariance of
`c`, and the geometric step from the plane to `L`.
-/

namespace Plane18

namespace Order3

namespace Mendelsohn

universe u

variable {α : Type u}

/-- `m` is semisymmetric: `x·(y·x) = y`. -/
def IsSemisymm (m : α → α → α) : Prop := ∀ x y, m x (m y x) = y

/-- `m` is idempotent: `x·x = x`. -/
def IsIdem (m : α → α → α) : Prop := ∀ x, m x x = x

section basic

variable {m : α → α → α} (hm : IsSemisymm m)
include hm

/-- `x·y = z ⇒ y·z = x`. -/
lemma rot {x y z : α} (h : m x y = z) : m y z = x := by rw [← h]; exact hm y x

/-- `x·y = z ⇒ z·x = y`. -/
lemma rot2 {x y z : α} (h : m x y = z) : m z x = y := rot hm (rot hm h)

lemma left_cancel {x y y' : α} (h : m x y = m x y') : y = y' :=
  calc y = m (m x y) x := (rot2 hm rfl).symm
    _ = m (m x y') x := by rw [h]
    _ = y' := rot2 hm rfl

lemma right_cancel {x x' y : α} (h : m x y = m x' y) : x = x' :=
  calc x = m y (m x y) := (hm y x).symm
    _ = m y (m x' y) := by rw [h]
    _ = x' := hm y x'

end basic

/-! ## Mendelsohn triple systems -/

/-- A Mendelsohn triple system on `α`: a ternary relation `T` (the cyclic triples) closed under
rotation, with `a ≠ b` in every triple, such that every ordered pair `(a, b)`, `a ≠ b`, lies in
exactly one triple `(a, b, c)`. -/
structure MTS (α : Type u) where
  T : α → α → α → Prop
  rot : ∀ {a b c}, T a b c → T b c a
  ne : ∀ {a b c}, T a b c → a ≠ b
  existsUnique : ∀ {a b}, a ≠ b → ∃! c, T a b c

open Classical in
/-- `MTS(α)` exists iff `α` carries an idempotent semisymmetric operation. -/
theorem nonempty_mts_iff : Nonempty (MTS α) ↔ ∃ m : α → α → α, IsIdem m ∧ IsSemisymm m := by
  constructor
  · rintro ⟨S⟩
    let m : α → α → α := fun a b =>
      if h : a = b then a else Classical.choose (S.existsUnique h).exists
    have hspec : ∀ a b, a ≠ b → S.T a b (m a b) := fun a b h => by
      simp only [m, dite_eq_right h]; exact Classical.choose_spec (S.existsUnique h).exists
    refine ⟨m, fun x => by simp [m], fun x y => ?_⟩
    by_cases hxy : y = x
    · subst hxy; simp [m]
    · have h1 := S.rot (hspec y x hxy)
      have hxz : x ≠ m y x := S.ne h1
      exact (S.existsUnique hxz).unique (hspec x _ hxz) h1
  · rintro ⟨m, hid, hm⟩
    have hrot : ∀ {a b c : α}, a ≠ b ∧ m a b = c → b ≠ c ∧ m b c = a := by
      rintro a b c ⟨hab, rfl⟩
      refine ⟨fun hbc => hab ?_, rot hm rfl⟩
      have := rot hm (rfl : m a b = m a b)
      rw [← hbc, hid] at this
      exact this.symm
    exact ⟨⟨fun a b c => a ≠ b ∧ m a b = c, hrot, fun h => h.1,
      fun h => ⟨m _ _, ⟨h, rfl⟩, fun _ hc => hc.2.symm⟩⟩⟩

/-! ## The search on `6` points

A partial table is a list `p` of values of the cells `i = 6x + y` (row-major), `i < p.length`.
`consistent p` checks: diagonal cells are idempotent, `x·y = z` forces `y·z = x` if that cell is
filled, and rows and columns have no repeated value. -/

/-- Necessary conditions on a partial `6 × 6` table (row-major list of cell values). -/
def consistent (p : List ℕ) : Bool :=
  (List.range p.length).all fun i => decide (
    (i / 6 = i % 6 → p.getD i 0 = i / 6) ∧
    (i % 6 * 6 + p.getD i 0 < p.length → p.getD (i % 6 * 6 + p.getD i 0) 0 = i / 6) ∧
    ∀ j < i, (j / 6 = i / 6 ∨ j % 6 = i % 6) → p.getD j 0 ≠ p.getD i 0)

/-- Depth-first search: `search n p` is `true` iff some extension of `p` by `n` values `< 6`
has all its prefixes consistent. -/
def search : ℕ → List ℕ → Bool
  | 0, p => consistent p
  | n + 1, p => consistent p && (List.range 6).any fun v => search n (p ++ [v])

/-- The search over all `6 × 6` tables fails (`27 931` nodes). -/
theorem search_six : search 36 [] = false := by native_decide

/-- Completeness of the search: a list of values `< 6` all of whose prefixes are consistent is
found. -/
theorem search_of_prefixes (L : List ℕ) (hL : L.length = 36)
    (hv : ∀ i (h : i < L.length), L[i] < 6) (hc : ∀ k ≤ 36, consistent (L.take k) = true) :
    ∀ n k, k + n = 36 → search n (L.take k) = true := by
  intro n
  induction n with
  | zero => intro k hk; simpa [search] using hc k (by omega)
  | succ n ih =>
    intro k hk
    have hk' : k < L.length := by omega
    simp only [search, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    refine ⟨hc k (by omega), L[k], hv k hk', ?_⟩
    have : L.take k ++ [L[k]] = L.take (k + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
    rw [this]
    exact ih (k + 1) (by omega)

section nat

variable (m : ℕ → ℕ → ℕ)

/-- The row-major table of `m` on `{0,…,5}`. -/
def table : List ℕ := (List.range 36).map fun i => m (i / 6) (i % 6)

lemma table_length : (table m).length = 36 := by simp [table]

lemma getD_take_table {k i : ℕ} (hi : i < k) (hk : k ≤ 36) :
    ((table m).take k).getD i 0 = m (i / 6) (i % 6) := by
  simp [table, List.getD_eq_getElem?_getD, hi,
    show i < 36 by omega]

variable {m}

lemma consistent_take (hlt : ∀ x y, x < 6 → y < 6 → m x y < 6)
    (hid : ∀ x, x < 6 → m x x = x) (hss : ∀ x y, x < 6 → y < 6 → m x (m y x) = y)
    (k : ℕ) (hk : k ≤ 36) : consistent ((table m).take k) = true := by
  have hlen : ((table m).take k).length = k := by simp [table_length, hk]
  simp only [consistent, hlen, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  have hx : i / 6 < 6 := by omega
  have hy : i % 6 < 6 := Nat.mod_lt _ (by omega)
  rw [getD_take_table m hi hk]
  have hz := hlt _ _ hx hy
  refine ⟨fun h => by rw [h, hid _ hy], fun hj => ?_, fun j hj hrc => ?_⟩
  · rw [getD_take_table m hj hk]
    have h1 : (i % 6 * 6 + m (i / 6) (i % 6)) / 6 = i % 6 := by omega
    have h2 : (i % 6 * 6 + m (i / 6) (i % 6)) % 6 = m (i / 6) (i % 6) := by omega
    rw [h1, h2]
    exact hss _ _ hy hx
  · rw [getD_take_table m (by omega) hk]
    intro heq
    have hjx : j / 6 < 6 := by omega
    have hjy : j % 6 < 6 := Nat.mod_lt _ (by omega)
    rcases hrc with h | h
    · -- same row: `y = (x·y)·x`
      rw [h] at heq
      have e1 := hss _ _ (hlt _ _ hx hjy) hjy
      have e2 := hss _ _ (hlt _ _ hx hy) hy
      rw [hss _ _ hjy hx] at e1
      rw [hss _ _ hy hx] at e2
      rw [heq] at e1
      omega
    · -- same column: `x = y·(x·y)`
      rw [h] at heq
      have e1 := hss _ _ hy hjx
      have e2 := hss _ _ hy hx
      rw [heq] at e1
      omega

/-- No idempotent semisymmetric operation on `{0,…,5} ⊆ ℕ`. -/
theorem no_idem_semisymm_nat (hlt : ∀ x y, x < 6 → y < 6 → m x y < 6)
    (hid : ∀ x, x < 6 → m x x = x) (hss : ∀ x y, x < 6 → y < 6 → m x (m y x) = y) : False := by
  have := search_of_prefixes (table m) (table_length m)
    (fun i h => by
      simp only [table, List.getElem_map, List.getElem_range]
      have : i < 36 := by simpa [table_length] using h
      exact hlt _ _ (by omega) (Nat.mod_lt _ (by omega)))
    (consistent_take hlt hid hss) 36 0 rfl
  simp [search_six] at this

end nat

/-- No idempotent semisymmetric operation on `Fin 6`. -/
theorem no_idem_semisymm_fin6 (q : Fin 6 → Fin 6 → Fin 6) (hid : IsIdem q) (hss : IsSemisymm q) :
    False := by
  let m : ℕ → ℕ → ℕ := fun x y => if h : x < 6 ∧ y < 6 then (q ⟨x, h.1⟩ ⟨y, h.2⟩ : ℕ) else 0
  have hm : ∀ (x y : Fin 6), m x y = q x y := fun x y => by simp [m]
  refine no_idem_semisymm_nat (m := m) (fun x y hx hy => ?_) (fun x hx => ?_) (fun x y hx hy => ?_)
  · simp [m, hx, hy]
  · have := hm ⟨x, hx⟩ ⟨x, hx⟩; rw [hid] at this; exact this
  · rw [show x = ((⟨x, hx⟩ : Fin 6) : ℕ) from rfl, show y = ((⟨y, hy⟩ : Fin 6) : ℕ) from rfl,
      hm, hm, hss]

/-- **No idempotent semisymmetric quasigroup of order `6`.** -/
theorem no_idem_semisymm_of_card_six [Finite α] (hα : Nat.card α = 6) (m : α → α → α)
    (hid : IsIdem m) (hss : IsSemisymm m) : False := by
  let e : α ≃ Fin 6 := Finite.equivFinOfCardEq hα
  refine no_idem_semisymm_fin6 (fun i j => e (m (e.symm i) (e.symm j))) (fun i => ?_)
    (fun i j => ?_)
  · simp [hid (e.symm i)]
  · simp [hss (e.symm i) (e.symm j)]

/-- **No Mendelsohn triple system of order `6`.** -/
theorem no_mts_of_card_six [Finite α] (hα : Nat.card α = 6) : IsEmpty (MTS α) := by
  rw [← not_nonempty_iff, nonempty_mts_iff]
  rintro ⟨m, hid, hss⟩
  exact no_idem_semisymm_of_card_six hα m hid hss

/-! ## The I1 lemma -/

/-- The square map `f x = x·x`. -/
def sqr (m : α → α → α) (x : α) : α := m x x

/-- The orbits of a map `f` with `f³ = id`. -/
def orbSetoid (f : α → α) (h3 : ∀ x, f (f (f x)) = x) : Setoid α where
  r x y := y = x ∨ y = f x ∨ y = f (f x)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | rfl | rfl) <;> simp [h3]
    · rintro x y z (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [h3]

section I1

variable {m : α → α → α} (hm : IsSemisymm m) (hI : ∀ x y, m x (m y y) = m (m x x) y)
include hm hI

/-- `f³ = id`: (I1) with `y = x·x` gives `x·f²(x) = f²(x)`, hence `f²(x)·f²(x) = x`. -/
theorem sqr_sqr_sqr (x : α) : sqr m (sqr m (sqr m x)) = x :=
  rot hm (hI x (m x x))

lemma sqr_injective : Function.Injective (sqr m) :=
  Function.LeftInverse.injective (g := fun x => sqr m (sqr m x)) (sqr_sqr_sqr hm hI)

/-- `f(x·f(a)) = x·a`. -/
lemma sqr_mul_sqr (x a : α) : sqr m (m x (sqr m a)) = m x a := by
  have h1 := rot hm (rfl : m x (sqr m a) = m x (sqr m a))
  have h2 : m a (sqr m (m x (sqr m a))) = x := (hI a _).trans h1
  exact (rot2 hm h2).symm

/-- `f(x)·a = f²(x·a)`. -/
lemma sqr_mul_left (x a : α) : m (sqr m x) a = sqr m (sqr m (m x a)) := by
  rw [← sqr_mul_sqr hm hI x a, sqr_sqr_sqr hm hI]
  exact (hI x a).symm

/-- `x·f(a) = f²(x·a)`. -/
lemma sqr_mul_right (x a : α) : m x (sqr m a) = sqr m (sqr m (m x a)) := by
  rw [← sqr_mul_sqr hm hI x a, sqr_sqr_sqr hm hI]

/-- The `f`-orbits. -/
abbrev orb : Setoid α := orbSetoid (sqr m) (sqr_sqr_sqr hm hI)

/-- The set `Q` of `f`-orbits. -/
abbrev Q := Quotient (orb hm hI)

lemma orb_iff (x y : α) : (orb hm hI) x y ↔ y = x ∨ y = sqr m x ∨ y = sqr m (sqr m x) := Iff.rfl

/-- The operation induced on the orbits. -/
def qmul : Q hm hI → Q hm hI → Q hm hI :=
  Quotient.map₂ m (by
    rintro x x' hx y y' hy
    have hx := (orb_iff hm hI x x').1 hx
    have hy := (orb_iff hm hI y y').1 hy
    refine (orb_iff hm hI _ _).2 ?_
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [sqr_mul_left hm hI, sqr_mul_right hm hI, sqr_sqr_sqr hm hI])

lemma qmul_mk (x y : α) : qmul hm hI ⟦x⟧ ⟦y⟧ = ⟦m x y⟧ := rfl

lemma mk_sqr (x : α) : (⟦sqr m x⟧ : Q hm hI) = ⟦x⟧ :=
  Quotient.sound ((orb_iff hm hI _ _).2 (Or.inr (Or.inr (sqr_sqr_sqr hm hI x).symm)))

lemma mk_iterate (k : ℕ) (x : α) : (⟦(sqr m)^[k] x⟧ : Q hm hI) = ⟦x⟧ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', mk_sqr, ih]

theorem qmul_idem : IsIdem (qmul hm hI) := by
  intro i
  induction i using Quotient.ind with
  | _ x => rw [qmul_mk]; exact mk_sqr hm hI x

theorem qmul_semisymm : IsSemisymm (qmul hm hI) := by
  intro i j
  induction i using Quotient.ind
  induction j using Quotient.ind
  rw [qmul_mk, qmul_mk, hm]

lemma iterate_mod (k : ℕ) (x : α) : (sqr m)^[k] x = (sqr m)^[k % 3] x := by
  conv_lhs => rw [← Nat.mod_add_div k 3, Function.iterate_add_apply]
  congr 1
  induction k / 3 with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply,
      show (sqr m)^[3] x = x from sqr_sqr_sqr hm hI x, ih]

lemma iterate_eq_zmod (k : ℕ) (x : α) :
    (sqr m)^[k] x = (sqr m)^[((k : ZMod 3)).val] x := by
  rw [ZMod.val_natCast, iterate_mod hm hI]

/-- `fᵃ(x)·b = f^{2a}(x·b)`. -/
lemma iterate_mul_left (a : ℕ) (x y : α) : m ((sqr m)^[a] x) y = (sqr m)^[2 * a] (m x y) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', sqr_mul_left hm hI, ih, Nat.mul_succ,
      show ∀ n, 2 * n + 2 = 2 * n + 1 + 1 from fun _ => rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- `x·f^b(y) = f^{2b}(x·y)`. -/
lemma iterate_mul_right (b : ℕ) (x y : α) : m x ((sqr m)^[b] y) = (sqr m)^[2 * b] (m x y) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', sqr_mul_right hm hI, ih, Nat.mul_succ,
      show ∀ n, 2 * n + 2 = 2 * n + 1 + 1 from fun _ => rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- `E (i, s) = fˢ (rep i)`. -/
noncomputable def toFun (p : Q hm hI × ZMod 3) : α := (sqr m)^[p.2.val] p.1.out

lemma mk_toFun (p : Q hm hI × ZMod 3) : (⟦toFun hm hI p⟧ : Q hm hI) = p.1 := by
  rw [toFun, mk_iterate, Quotient.out_eq]

variable (hfree : ∀ x, m x x ≠ x)
include hfree

lemma iterate_inj {a b : ℕ} (ha : a < 3) (hb : b < 3) (x : α)
    (h : (sqr m)^[a] x = (sqr m)^[b] x) : a = b := by
  have h1 : sqr m x ≠ x := hfree x
  have h2 : sqr m (sqr m x) ≠ x := fun h' => h1 (by
    conv_rhs => rw [← sqr_sqr_sqr hm hI x, h'])
  have h3 : sqr m (sqr m x) ≠ sqr m x := fun h' => h1 (sqr_injective hm hI h')
  interval_cases a <;> interval_cases b <;> first
    | rfl
    | (simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
       first
        | exact absurd h.symm h1 | exact absurd h h1 | exact absurd h.symm h2
        | exact absurd h h2 | exact absurd h.symm h3 | exact absurd h h3)

lemma toFun_bijective : Function.Bijective (toFun hm hI) := by
  constructor
  · rintro ⟨i, s⟩ ⟨j, u⟩ h
    have hij : i = j := by
      have := mk_toFun hm hI (i, s)
      rw [h, mk_toFun] at this
      exact this.symm
    subst hij
    have := iterate_inj hm hI hfree (ZMod.val_lt s) (ZMod.val_lt u) _ h
    simp [ZMod.val_injective _ this]
  · intro y
    have h := (orb_iff hm hI _ _).1 (Quotient.mk_out (s := orb hm hI) y)
    rcases h with h | h | h
    · exact ⟨(⟦y⟧, 0), h.symm⟩
    · exact ⟨(⟦y⟧, 1), h.symm⟩
    · exact ⟨(⟦y⟧, 2), h.symm⟩

/-- **`E : Q × ℤ/3 ≃ α`**, `E (i, s) = fˢ (rep i)`. -/
noncomputable def E : Q hm hI × ZMod 3 ≃ α :=
  Equiv.ofBijective (toFun hm hI) (toFun_bijective hm hI hfree)

lemma E_apply (p : Q hm hI × ZMod 3) : E hm hI hfree p = (sqr m)^[p.2.val] p.1.out := rfl

/-- `E (i, s + 1) = f (E (i, s))`: `s` is the position in the `f`-orbit. -/
theorem E_add_one (i : Q hm hI) (s : ZMod 3) :
    E hm hI hfree (i, s + 1) = sqr m (E hm hI hfree (i, s)) := by
  rw [E_apply, E_apply, ← Function.iterate_succ_apply' (sqr m),
    iterate_eq_zmod hm hI (s.val.succ)]
  simp

/-- The "cocycle" `c(i, j)`: `rep i · rep j = E (q(i,j), c(i,j))`. -/
noncomputable def cocycle (i j : Q hm hI) : ZMod 3 := ((E hm hI hfree).symm (m i.out j.out)).2

lemma E_symm_fst (y : α) : ((E hm hI hfree).symm y).1 = ⟦y⟧ := by
  conv_rhs => rw [← (E hm hI hfree).apply_symm_apply y]
  exact (mk_toFun hm hI _).symm

/-- **`E (i,s) · E (j,u) = E (q(i,j), c(i,j) − s − u)`.** -/
theorem E_mul (i j : Q hm hI) (s u : ZMod 3) :
    m (E hm hI hfree (i, s)) (E hm hI hfree (j, u)) =
      E hm hI hfree (qmul hm hI i j, cocycle hm hI hfree i j - s - u) := by
  have hrep : m i.out j.out = E hm hI hfree (qmul hm hI i j, cocycle hm hI hfree i j) := by
    have hq : qmul hm hI i j = ((E hm hI hfree).symm (m i.out j.out)).1 := by
      rw [E_symm_fst, ← qmul_mk, Quotient.out_eq, Quotient.out_eq]
    rw [hq, cocycle, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [E_apply, E_apply, iterate_mul_left hm hI, iterate_mul_right hm hI,
    ← Function.iterate_add_apply, hrep, E_apply, E_apply, ← Function.iterate_add_apply,
    iterate_eq_zmod hm hI]
  congr 2
  have h3 : (3 : ZMod 3) = 0 := rfl
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  linear_combination (s + u) * h3

/-- `|α| = 3 |Q|`. -/
theorem card_eq : Nat.card α = 3 * Nat.card (Q hm hI) := by
  rw [← Nat.card_congr (E hm hI hfree), Nat.card_prod, Nat.card_zmod, mul_comm]

end I1

/-- **The I1 lemma.** For a semisymmetric operation `m` without idempotent elements satisfying
(I1) `x·(y·y) = (x·x)·y`, the square map `f` is a fixed-point-free permutation with `f³ = id`, and
`α ≅ Q × ℤ/3` with `(i,s)·(j,u) = (q(i,j), c(i,j) − s − u)` for an idempotent semisymmetric
operation `q` on `Q` (the `f`-orbits), `E (i, s + 1) = f (E (i, s))`. -/
theorem i1_structure (m : α → α → α) (hm : IsSemisymm m) (hfree : ∀ x, m x x ≠ x)
    (hI : ∀ x y, m x (m y y) = m (m x x) y) :
    (∀ x, sqr m (sqr m (sqr m x)) = x) ∧ (∀ x, sqr m x ≠ x) ∧
    ∃ (Q : Type u) (q : Q → Q → Q) (c : Q → Q → ZMod 3) (E : Q × ZMod 3 ≃ α),
      IsIdem q ∧ IsSemisymm q ∧ (∀ i s, E (i, s + 1) = sqr m (E (i, s))) ∧
      ∀ i j s u, m (E (i, s)) (E (j, u)) = E (q i j, c i j - s - u) :=
  ⟨sqr_sqr_sqr hm hI, hfree, Q hm hI, qmul hm hI, cocycle hm hI hfree, E hm hI hfree,
    qmul_idem hm hI, qmul_semisymm hm hI, E_add_one hm hI hfree, E_mul hm hI hfree⟩

/-- **Corollary.** No semisymmetric operation without idempotent elements satisfying (I1) on a set
with `18` elements. -/
theorem no_i1_of_card_18 [Finite α] (hα : Nat.card α = 18) (m : α → α → α) (hm : IsSemisymm m)
    (hfree : ∀ x, m x x ≠ x) (hI : ∀ x y, m x (m y y) = m (m x x) y) : False := by
  have hc := card_eq hm hI hfree
  have : Finite (Q hm hI) := Quotient.finite _
  exact no_idem_semisymm_of_card_six (α := Q hm hI) (by omega) _ (qmul_idem hm hI)
    (qmul_semisymm hm hI)

end Mendelsohn

end Order3

end Plane18
