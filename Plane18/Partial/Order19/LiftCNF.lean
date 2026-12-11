import Mathlib
import Plane18.Cert.Lrat

/-!
# A verified CNF encoding of partial lifts on a sub-grid of big cells (`p = 19`)

Notes: `plane11-work/code18/theory/o19small/NOTES.md` §2 (`lc.py`, `lemmaF.py`),
`theory/lean19R/NOTES.md`.

A `Layout` is a finite set of cells `c`, each with a row, a column and a size, and a list of
lines (rows `(true, i)` / columns `(false, j)`) on which R1 is imposed. `Valid L S` is the
predicate of `lc.py` restricted to these cells (`S c ⊆ ℤ₁₉`):

* `0 ∉ S c`, `|S c| = size c`;
* cells on a common line are disjoint;
* R1 on the listed lines: every `d ≠ 0` is `x - (x - d)` for exactly one `(c, x)` with `c` on the
  line and `x, x - d ∈ S c`;
* cross differences of two parallel lines at most once: for rows `i ≠ i'`, the pairs
  `(x, x - d)` with `x ∈ S (i, j)`, `x - d ∈ S (i', j)` over the common columns `j` are at most
  one for each `d ≠ 0`; the same for columns.

`encode L us` is a CNF written in Lean (no auxiliary counters: cardinalities by forbidding
subsets, at-most-one by pairs, product variables `p_{c,z,d} = [z ∈ S c ∧ z - d ∈ S c]`), with unit
clauses `us` (`z ∈ S c`). **`sat_encode`**: a valid `S` satisfying the units gives a satisfying
assignment (proved). Hence **`no_valid_of_check`**: an LRAT proof accepted by the LRAT checker of
Lean core (`Std.Tactic.BVDecide.LRAT`, proved sound in core) excludes all valid `S`.
**`no_valid_of_check_unit`**: with one unit `1 ∈ S c₀` (no loss: `Valid` is invariant under
`z ↦ u z`, `valid_scale`).
-/

open Std.Sat Std.Tactic.BVDecide

namespace Plane18.Order19.LiftCNF

/-- A sub-grid of cells. Lines: `(true, i)` is row `i`, `(false, j)` is column `j`. -/
structure Layout where
  n : ℕ
  row : Fin n → ℕ
  col : Fin n → ℕ
  size : Fin n → ℕ
  r1 : List (Bool × ℕ)

namespace Layout

variable (L : Layout)

/-- Position along orientation `o` (`true`: the row index, `false`: the column index). -/
def pos (o : Bool) (c : Fin L.n) : ℕ := if o then L.row c else L.col c

/-- The transversal index (`true`: the column, `false`: the row). -/
def tr (o : Bool) (c : Fin L.n) : ℕ := if o then L.col c else L.row c

/-- Different cells sit at different grid positions. -/
def Inj : Prop := ∀ c c' : Fin L.n, L.row c = L.row c' → L.col c = L.col c' → c = c'

/-- The conditions of `lc.py` on the cells of the layout. -/
structure Valid (S : Fin L.n → Finset (ZMod 19)) : Prop where
  zero : ∀ c, (0 : ZMod 19) ∉ S c
  card : ∀ c, (S c).card = L.size c
  disj : ∀ o c c', c ≠ c' → L.pos o c = L.pos o c' → ∀ z, z ∈ S c → z ∉ S c'
  r1 : ∀ ℓ ∈ L.r1, ∀ d : ZMod 19, d ≠ 0 →
    ∃! q : Fin L.n × ZMod 19, L.pos ℓ.1 q.1 = ℓ.2 ∧ q.2 ∈ S q.1 ∧ q.2 - d ∈ S q.1
  cross : ∀ o (c1 c2 c3 c4 : Fin L.n), L.pos o c1 = L.pos o c3 → L.pos o c2 = L.pos o c4 →
    L.pos o c1 ≠ L.pos o c2 → L.tr o c1 = L.tr o c2 → L.tr o c3 = L.tr o c4 →
    ∀ x y d : ZMod 19, d ≠ 0 → x ∈ S c1 → x - d ∈ S c2 → y ∈ S c3 → y - d ∈ S c4 →
      c1 = c3 ∧ x = y

end Layout

open Layout

/-! ## The encoder -/

/-- The elements of `ℤ₁₉`. -/
def zs : List (ZMod 19) := List.finRange 19

/-- The nonzero elements. -/
def nz : List (ZMod 19) := zs.filter (· ≠ 0)

/-- Ordered pairs `(x, y)`, `x` before `y` in the list, `x ≠ y`. -/
def pairs {α : Type*} [DecidableEq α] : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.filter (· ≠ x)).map (x, ·) ++ pairs xs

abbrev Cl := List (ℕ × Bool)

variable (L : Layout)

def cells : List (Fin L.n) := List.finRange L.n

/-- Variable `[z ∈ S c]`. -/
def xv (c : Fin L.n) (z : ZMod 19) : ℕ := c.val * 19 + z.val

/-- Variable `[z ∈ S c ∧ z - d ∈ S c]`. -/
def pv (c : Fin L.n) (z d : ZMod 19) : ℕ := L.n * 19 + (c.val * 19 + z.val) * 19 + d.val

def cZero : List Cl := (cells L).map fun c => [(xv L c 0, false)]

def cAtMost : List Cl := (cells L).flatMap fun c =>
  (zs.sublistsLen (L.size c + 1)).map fun T => T.map fun z => (xv L c z, false)

def cAtLeast : List Cl := (cells L).flatMap fun c =>
  (zs.sublistsLen (20 - L.size c)).map fun T => T.map fun z => (xv L c z, true)

def cDisj : List Cl := [true, false].flatMap fun o =>
  ((pairs (cells L)).filter fun p => L.pos o p.1 = L.pos o p.2).flatMap fun p =>
    zs.map fun z => [(xv L p.1 z, false), (xv L p.2 z, false)]

def cProd : List Cl := (cells L).flatMap fun c => zs.flatMap fun z => nz.flatMap fun d =>
  [[(pv L c z d, false), (xv L c z, true)], [(pv L c z d, false), (xv L c (z - d), true)],
    [(pv L c z d, true), (xv L c z, false), (xv L c (z - d), false)]]

def lineCells (o : Bool) (i : ℕ) : List (Fin L.n) := (cells L).filter fun c => L.pos o c = i

def r1Entries (ℓ : Bool × ℕ) : List (Fin L.n × ZMod 19) :=
  (lineCells L ℓ.1 ℓ.2).flatMap fun c => zs.map fun z => (c, z)

def cR1 : List Cl := L.r1.flatMap fun ℓ => nz.flatMap fun d =>
  ((r1Entries L ℓ).map fun e => (pv L e.1 e.2 d, true)) ::
    (pairs (r1Entries L ℓ)).map fun p => [(pv L p.1.1 p.1.2 d, false), (pv L p.2.1 p.2.2 d, false)]

def lineIdx (o : Bool) : List ℕ := ((cells L).map (L.pos o)).dedup

def crossEntries (o : Bool) (i i' : ℕ) : List (Fin L.n × Fin L.n × ZMod 19) :=
  (lineCells L o i).flatMap fun c1 =>
    ((lineCells L o i').filter fun c2 => L.tr o c1 = L.tr o c2).flatMap fun c2 =>
      zs.map fun z => (c1, c2, z)

def cCross : List Cl := [true, false].flatMap fun o => (pairs (lineIdx L o)).flatMap fun ii =>
  nz.flatMap fun d => (pairs (crossEntries L o ii.1 ii.2)).map fun p =>
    [(xv L p.1.1 p.1.2.2, false), (xv L p.1.2.1 (p.1.2.2 - d), false),
      (xv L p.2.1 p.2.2.2, false), (xv L p.2.2.1 (p.2.2.2 - d), false)]

def cUnit (us : List (Fin L.n × ZMod 19)) : List Cl := us.map fun u => [(xv L u.1 u.2, true)]

def clauses (us : List (Fin L.n × ZMod 19)) : List Cl :=
  cZero L ++ cAtMost L ++ cAtLeast L ++ cDisj L ++ cProd L ++ cR1 L ++ cCross L ++ cUnit L us

def toCNF (l : List Cl) : CNF Nat := ⟨(l.map CNF.Clause.ofLiterals).toArray⟩

/-- The CNF of the layout with unit clauses `us`. -/
def encode (us : List (Fin L.n × ZMod 19)) : CNF Nat := toCNF (clauses L us)

/-! ## Soundness of the encoder -/

theorem eval_toCNF (l : List Cl) (a : ℕ → Bool) (h : ∀ cl ∈ l, ∃ p ∈ cl, a p.1 = p.2) :
    (toCNF l).eval a = true := by
  simp only [toCNF, CNF.eval, List.all_toArray, List.all_map, List.all_eq_true,
    Function.comp_apply, CNF.Clause.eval, CNF.Clause.literals_ofLiterals, List.any_eq_true,
    beq_iff_eq]
  intro cl hcl
  obtain ⟨p, hp, hpa⟩ := h cl hcl
  exact ⟨p, hp, hpa⟩

lemma mem_pairs {α : Type*} [DecidableEq α] {l : List α} {x y : α} (h : (x, y) ∈ pairs l) :
    x ∈ l ∧ y ∈ l ∧ x ≠ y := by
  induction l with
  | nil => simp [pairs] at h
  | cons a l ih =>
    simp only [pairs, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
    rcases h with ⟨b, ⟨hb, hba⟩, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb, fun e => by simp [e] at hba⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

lemma mem_zs (z : ZMod 19) : z ∈ zs := List.mem_finRange z

lemma mem_nz {d : ZMod 19} : d ∈ nz ↔ d ≠ 0 := by simp [nz, mem_zs]

lemma nodup_zs : zs.Nodup := List.nodup_finRange 19

lemma length_zs : zs.length = 19 := List.length_finRange (n := 19)

/-- The cells as a function of a natural number. -/
def cellSet (S : Fin L.n → Finset (ZMod 19)) (k : ℕ) : Finset (ZMod 19) :=
  if h : k < L.n then S ⟨k, h⟩ else ∅

/-- The assignment given by `S`. -/
def assign (S : Fin L.n → Finset (ZMod 19)) (v : ℕ) : Bool :=
  if v < L.n * 19 then decide (((v % 19 : ℕ) : ZMod 19) ∈ cellSet L S (v / 19))
  else
    let w := v - L.n * 19
    decide ((((w / 19) % 19 : ℕ) : ZMod 19) ∈ cellSet L S (w / 361) ∧
      (((w / 19) % 19 : ℕ) : ZMod 19) - ((w % 19 : ℕ) : ZMod 19) ∈ cellSet L S (w / 361))

lemma cellSet_val (S : Fin L.n → Finset (ZMod 19)) (c : Fin L.n) : cellSet L S c.val = S c := by
  simp [cellSet, c.isLt]

lemma assign_xv (S : Fin L.n → Finset (ZMod 19)) (c : Fin L.n) (z : ZMod 19) :
    assign L S (xv L c z) = decide (z ∈ S c) := by
  have hz := ZMod.val_lt z
  have hc := c.isLt
  have h0 : c.val * 19 + z.val < L.n * 19 := by omega
  have h1 : (c.val * 19 + z.val) / 19 = c.val := by omega
  have h2 : (c.val * 19 + z.val) % 19 = z.val := by omega
  simp only [assign, xv, h0, ite_true, h1, h2, ZMod.natCast_zmod_val, cellSet_val]

lemma assign_pv (S : Fin L.n → Finset (ZMod 19)) (c : Fin L.n) (z d : ZMod 19) :
    assign L S (pv L c z d) = decide (z ∈ S c ∧ z - d ∈ S c) := by
  have hz := ZMod.val_lt z
  have hd := ZMod.val_lt d
  have hc := c.isLt
  have h0 : ¬ (L.n * 19 + (c.val * 19 + z.val) * 19 + d.val < L.n * 19) := by omega
  have h1 : (L.n * 19 + (c.val * 19 + z.val) * 19 + d.val - L.n * 19) / 361 = c.val := by omega
  have h2 : (L.n * 19 + (c.val * 19 + z.val) * 19 + d.val - L.n * 19) / 19 % 19 = z.val := by
    omega
  have h3 : (L.n * 19 + (c.val * 19 + z.val) * 19 + d.val - L.n * 19) % 19 = d.val := by omega
  simp only [assign, pv, h0, ite_false, h1, h2, h3, ZMod.natCast_zmod_val, cellSet_val]

variable {L}

/-- **Soundness of the encoder**: a valid `S` satisfying the units satisfies `encode L us`. -/
theorem sat_encode (hinj : L.Inj) {S : Fin L.n → Finset (ZMod 19)} (hS : L.Valid S)
    {us : List (Fin L.n × ZMod 19)} (hus : ∀ u ∈ us, u.2 ∈ S u.1) :
    (encode L us).eval (assign L S) = true := by
  classical
  apply eval_toCNF
  intro cl hcl
  simp only [clauses, List.mem_append] at hcl
  rcases hcl with ((((((h | h) | h) | h) | h) | h) | h) | h
  · -- zero
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp h
    exact ⟨_, List.mem_singleton_self _, by simp [assign_xv, hS.zero c]⟩
  · -- at most `size`
    simp only [cAtMost, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, -, T, hT, rfl⟩ := h
    rw [List.mem_sublistsLen] at hT
    by_contra hne
    push Not at hne
    have hsub : T.toFinset ⊆ S c := by
      intro z hz
      have := hne _ (List.mem_map_of_mem (List.mem_toFinset.mp hz))
      simpa [assign_xv] using this
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (nodup_zs.sublist hT.1), hT.2, hS.card c] at this
    omega
  · -- at least `size`
    simp only [cAtLeast, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, -, T, hT, rfl⟩ := h
    rw [List.mem_sublistsLen] at hT
    by_contra hne
    push Not at hne
    have hsub : S c ⊆ Finset.univ \ T.toFinset := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and]
      intro hzT
      have := hne _ (List.mem_map_of_mem hzT)
      simp [assign_xv, hz] at this
    have h1 := Finset.card_le_card hsub
    have hTn := nodup_zs.sublist hT.1
    have hlen : T.length ≤ 19 := by
      have := hT.1.length_le; rwa [length_zs] at this
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      List.toFinset_card_of_nodup hTn, hT.2, hS.card c] at h1
    omega
  · -- disjoint cells on a line
    simp only [cDisj, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨o, -, ⟨⟨c, c'⟩, ⟨hp, hpos⟩, z, -, rfl⟩⟩ := h
    obtain ⟨-, -, hne⟩ := mem_pairs hp
    by_cases hz : z ∈ S c
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [assign_xv, hS.disj o c c' hne hpos z hz]⟩
    · exact ⟨_, List.mem_cons_self, by simp [assign_xv, hz]⟩
  · -- product variables
    simp only [cProd, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨c, -, z, -, d, -, h⟩ := h
    rcases h with rfl | rfl | rfl
    · by_cases hz : z ∈ S c
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp [assign_xv, hz]⟩
      · exact ⟨_, List.mem_cons_self, by simp [assign_pv, hz]⟩
    · by_cases hz : z - d ∈ S c
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp [assign_xv, hz]⟩
      · exact ⟨_, List.mem_cons_self, by simp [assign_pv, hz]⟩
    · by_cases hz : z ∈ S c
      · by_cases hz' : z - d ∈ S c
        · exact ⟨_, List.mem_cons_self, by simp [assign_pv, hz, hz']⟩
        · exact ⟨(xv L c (z - d), false), by simp, by simp [assign_xv, hz']⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [assign_xv, hz]⟩
  · -- R1
    simp only [cR1, List.mem_flatMap, List.mem_cons, List.mem_map] at h
    obtain ⟨ℓ, hℓ, d, hd, h⟩ := h
    have hd0 := mem_nz.mp hd
    obtain ⟨q, hq, huniq⟩ := hS.r1 ℓ hℓ d hd0
    have hent : ∀ e ∈ r1Entries L ℓ, L.pos ℓ.1 e.1 = ℓ.2 := by
      intro e he
      simp only [r1Entries, lineCells, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
        List.mem_map] at he
      obtain ⟨c, ⟨-, hc⟩, z, -, rfl⟩ := he
      exact hc
    rcases h with rfl | ⟨⟨e, e'⟩, hp, rfl⟩
    · refine ⟨(pv L q.1 q.2 d, true), List.mem_map.mpr ⟨q, ?_, rfl⟩, by simp [assign_pv, hq.2]⟩
      simp only [r1Entries, lineCells, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
        List.mem_map]
      exact ⟨q.1, ⟨List.mem_finRange _, hq.1⟩, q.2, mem_zs _, rfl⟩
    · obtain ⟨he, he', hne⟩ := mem_pairs hp
      by_cases h1 : e.2 ∈ S e.1 ∧ e.2 - d ∈ S e.1
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
        have := huniq e ⟨hent e he, h1⟩
        simp only [assign_pv, decide_eq_false_iff_not]
        intro h2
        exact hne (this.trans (huniq e' ⟨hent e' he', h2⟩).symm)
      · exact ⟨_, List.mem_cons_self, by simp only [assign_pv, h1, decide_false]⟩
  · -- cross differences
    simp only [cCross, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, -, ⟨i, i'⟩, hii, d, hd, ⟨⟨c1, c2, z⟩, ⟨c3, c4, z'⟩⟩, hp, rfl⟩ := h
    have hd0 := mem_nz.mp hd
    obtain ⟨-, -, hii'⟩ := mem_pairs hii
    obtain ⟨he, he', hne⟩ := mem_pairs hp
    have hent : ∀ a b x, (a, b, x) ∈ crossEntries L o i i' →
        L.pos o a = i ∧ L.pos o b = i' ∧ L.tr o a = L.tr o b := by
      intro a b x hx
      simp only [crossEntries, lineCells, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
        List.mem_map, Prod.mk.injEq] at hx
      obtain ⟨a', ⟨-, ha⟩, b', ⟨⟨-, hb⟩, htr⟩, x', -, rfl, rfl, rfl⟩ := hx
      exact ⟨ha, hb, htr⟩
    obtain ⟨h1, h2, h3⟩ := hent _ _ _ he
    obtain ⟨h4, h5, h6⟩ := hent _ _ _ he'
    by_contra hall
    push Not at hall
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      assign_xv, ne_eq, decide_eq_false_iff_not, not_not] at hall
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hall
    obtain ⟨rfl, rfl⟩ := hS.cross o c1 c2 c3 c4 (h1.trans h4.symm) (h2.trans h5.symm)
      (by rw [h1, h2]; exact hii') h3 h6 z z' d hd0 hz1 hz2 hz3 hz4
    have : c2 = c4 := by
      have hpos : L.pos o c2 = L.pos o c4 := h2.trans h5.symm
      have htr : L.tr o c2 = L.tr o c4 := h3.symm.trans h6
      cases o
      · exact hinj _ _ (by simpa [Layout.tr] using htr) (by simpa [Layout.pos] using hpos)
      · exact hinj _ _ (by simpa [Layout.pos] using hpos) (by simpa [Layout.tr] using htr)
    exact hne (by rw [this])
  · -- units
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact ⟨_, List.mem_singleton_self _, by simp [assign_xv, hus u hu]⟩

/-! ## LRAT check -/

/-- Check an LRAT proof (text or binary) against a CNF with the LRAT checker of Lean core. -/
def checkBytes (cnf : CNF Nat) (lrat : ByteArray) : Bool :=
  match LRAT.parseLRATProof lrat with
  | .ok p => LRAT.check p cnf
  | .error _ => false

theorem unsat_of_checkBytes (cnf : CNF Nat) (lrat : ByteArray) (h : checkBytes cnf lrat = true) :
    cnf.Unsat := by
  unfold checkBytes at h
  split at h
  · exact LRAT.check_sound _ _ h
  · contradiction

/-- An accepted LRAT proof for `encode L us` excludes every valid `S` satisfying the units. -/
theorem no_valid_of_check (hinj : L.Inj) {us : List (Fin L.n × ZMod 19)} {lrat : ByteArray}
    (h : checkBytes (encode L us) lrat = true) :
    ¬ ∃ S, L.Valid S ∧ ∀ u ∈ us, u.2 ∈ S u.1 := by
  rintro ⟨S, hS, hus⟩
  have h1 := sat_encode hinj hS hus
  rw [unsat_of_checkBytes _ _ h (assign L S)] at h1
  exact Bool.false_ne_true h1

/-! ## Scaling -/

instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- Multiply every cell by `u`. -/
def scale (u : ZMod 19) (S : Fin L.n → Finset (ZMod 19)) : Fin L.n → Finset (ZMod 19) :=
  fun c => (S c).image (u * ·)

lemma mem_scale {u : ZMod 19} (hu : u ≠ 0) {S : Fin L.n → Finset (ZMod 19)} {c : Fin L.n}
    {y : ZMod 19} : y ∈ scale u S c ↔ u⁻¹ * y ∈ S c := by
  simp only [scale, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  · intro h
    exact ⟨_, h, by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]⟩

theorem valid_scale {S : Fin L.n → Finset (ZMod 19)} (hS : L.Valid S) {u : ZMod 19}
    (hu : u ≠ 0) : L.Valid (scale u S) where
  zero c := by rw [mem_scale hu, mul_zero]; exact hS.zero c
  card c := by
    rw [scale, Finset.card_image_of_injective _ (mul_right_injective₀ hu)]; exact hS.card c
  disj o c c' hne hpos z hz hz' :=
    hS.disj o c c' hne hpos _ ((mem_scale hu).1 hz) ((mem_scale hu).1 hz')
  r1 ℓ hℓ d hd := by
    have hu' := inv_ne_zero hu
    obtain ⟨⟨c, x⟩, hx, huniq⟩ := hS.r1 ℓ hℓ (u⁻¹ * d) (mul_ne_zero hu' hd)
    refine ⟨⟨c, u * x⟩, ⟨hx.1, ?_, ?_⟩, ?_⟩
    · rw [mem_scale hu, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]; exact hx.2.1
    · rw [mem_scale hu, mul_sub, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]; exact hx.2.2
    · rintro ⟨c', y⟩ ⟨hpos, hy1, hy2⟩
      rw [mem_scale hu] at hy1 hy2
      rw [mul_sub] at hy2
      have := huniq ⟨c', u⁻¹ * y⟩ ⟨hpos, hy1, hy2⟩
      simp only [Prod.mk.injEq] at this ⊢
      refine ⟨this.1, ?_⟩
      rw [← this.2, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  cross o c1 c2 c3 c4 h13 h24 h12 ht12 ht34 x y d hd hx hx' hy hy' := by
    rw [mem_scale hu] at hx hx' hy hy'
    rw [mul_sub] at hx' hy'
    obtain ⟨h, hxy⟩ := hS.cross o c1 c2 c3 c4 h13 h24 h12 ht12 ht34 _ _ _
      (mul_ne_zero (inv_ne_zero hu) hd) hx hx' hy hy'
    exact ⟨h, mul_left_cancel₀ (inv_ne_zero hu) hxy⟩

/-- With the normalisation `1 ∈ S c₀` (`c₀` a cell of positive size) as the only unit clause, an
accepted LRAT proof excludes every valid `S`. -/
theorem no_valid_of_check_unit (hinj : L.Inj) (c0 : Fin L.n) (hc0 : 0 < L.size c0)
    {lrat : ByteArray} (h : checkBytes (encode L [(c0, 1)]) lrat = true) :
    ¬ ∃ S, L.Valid S := by
  rintro ⟨S, hS⟩
  rw [← hS.card c0] at hc0
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc0
  have hx0 : x ≠ 0 := fun e => hS.zero c0 (e ▸ hx)
  refine no_valid_of_check hinj h ⟨scale x⁻¹ S, valid_scale hS (inv_ne_zero hx0), ?_⟩
  intro u hu
  simp only [List.mem_singleton] at hu
  subst hu
  rw [mem_scale (inv_ne_zero hx0), inv_inv, mul_one]; exact hx

end Plane18.Order19.LiftCNF
