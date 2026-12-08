import Mathlib
import Plane18.Cert.Lrat

/-!
# Certificate for the computer part of Proposition `o57` (`small-words.tex`)

Proposition `o57` (case `f = 7`): a collineation `t` of order `3` normalizing a collineation `σ` of
order `19` of a plane of order `18` would give a "partial symmetric lift": five rows (the fixed line
orbits through `X`) of the difference matrix `S_ij ⊆ ℤ/19`, `i < 5`, `j < 17`, over one of
`49` classes `K` of fixed-row blocks (`agents/o57/fa_classes.txt`, enumerated by `fa2.py`). The
paper shows by SAT (CaDiCaL + LRAT) that no such lift exists for any of the `49` classes.

This file states that finite problem precisely (`Core`, `Lift`) and connects it to the LRAT checker
of Lean core:

* `K c` : the `5 × 17` block of class `c` (`classes`, copied from `fa_classes.txt`): row
  `"fffff:aaaa"` has entry `f_j` on the fixed column `j < 5` and `a_k` on the three columns
  `5 + 3k + r` of cycle `k`.
* `colPerm` : the action of `t` on the `17` columns (identity on `0..4`, `3`-cycles on the blocks).
* `Core K S` : the necessary conditions encoded by `agents/o57/partlift.py` (rows `R = {0..4}`,
  no fixed column set): `0 ∉ S_ij`, `|S_ij| = K_ij`, every row partitions `(ℤ/19)ˣ`, every
  column has pairwise disjoint entries, every pair of rows (equal or not) has each nonzero
  difference exactly once, every pair of columns has each nonzero difference at most once, and
  the `t`-symmetry `x ∈ S_ij ↔ 7x ∈ S_{i, colPerm j}`.
* `Lift K S` : `Core K S` plus the normalization `1 ∈ S_{0, j₀}` (`j₀` the first nonzero entry of
  row `0`); `exists_lift_of_core` proves that the normalization is no loss (scaling by a unit).
* `checkBytes` : `LRAT.check` on a text or binary LRAT proof (`unsat_of_checkBytes`).
* `EncodingHyp K cnf` : every lift gives a satisfying assignment of `cnf`. This is the **gap**: the
  CNF is written by `partlift.py` (pysat sequential counters), not by a Lean encoder, so this
  direction is a hypothesis, not a theorem (see `theory/certO57/NOTES.md`).
* `no_core_of_check` : `EncodingHyp K cnf` and an accepted LRAT proof give `¬ ∃ S, Core K S`.

The `49` checks themselves are run by `scripts/O57Check.lean` (compiled code of the same
`checkBytes` and `parseDimacs`, i.e. the trust of `native_decide`); the certificates are too
large for the repository (up to `5.6 GB` of text LRAT per class).

Not formalized here (besides `EncodingHyp`): that the geometry gives `Core K'` for the fixed-row
block `K'` of the plane, and that every admissible `K'` is equivalent to one of the `49` classes
under `S₅ × S₅ × S₄` (rows, fixed columns, cycle blocks; `Core` is invariant under these).
-/

open Std.Sat Std.Tactic.BVDecide

namespace Plane18.Cert.O57

/-! ## LRAT check on raw bytes (text or binary LRAT) -/

/-- Check an LRAT proof given as raw bytes (text or binary format) against a CNF. -/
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

/-! ## The 49 classes -/

/-- The `49` classes of fixed-row blocks `(f | a)` (`agents/o57/fa_classes.txt`, in order). -/
def classes : List String := [
  "00000:0222 00000:3111 00033:1012 00303:1120 00330:1201",
  "00000:0222 00000:3111 00033:1012 00303:1120 03003:1201",
  "00000:0222 00000:3111 00033:1012 00303:1120 03030:1120",
  "00000:0222 00000:3111 00033:1012 00303:1120 03300:1012",
  "00000:0222 00003:2012 00030:2120 00300:2201 00333:0111",
  "00000:0222 00003:2012 00030:2120 00300:2201 03003:1210",
  "00000:0222 00003:2012 00030:2120 00303:1210 00330:1102",
  "00000:0222 00003:2012 00030:2120 00303:1210 03033:0111",
  "00000:0222 00003:2012 00030:2120 00303:1210 03300:1021",
  "00000:0222 00003:2012 00030:2120 00330:1102 03033:0111",
  "00000:0222 00003:2012 00030:2120 00330:1102 03300:1021",
  "00000:0222 00003:2012 00030:2120 00333:0111 03300:1021",
  "00000:0222 00003:2012 00033:1210 00330:1021 03030:1102",
  "00000:0222 00003:2012 00033:1210 00330:1021 03303:0111",
  "00000:0222 00003:2012 00033:1210 00330:1102 03303:0111",
  "00000:0222 00003:2012 00330:1021 03030:1102 03303:0111",
  "00000:0222 00003:2012 00330:1021 03030:1102 30033:0111",
  "00000:0222 00003:2012 00330:1021 03030:1102 30300:1102",
  "00000:0222 00003:2012 00330:1021 03030:1102 33000:1021",
  "00000:0222 00003:2012 00330:1021 03033:0111 30303:0111",
  "00000:0222 00003:2012 00330:1021 03033:0111 33000:1021",
  "00000:0222 00003:2012 00330:1102 03033:0111 30303:0111",
  "00000:0222 00003:2012 00330:1102 03033:0111 33000:1102",
  "00000:0222 00033:1012 00303:1120 00330:1201 03003:1201",
  "00000:0222 00033:1012 00303:1120 03003:1201 03330:0111",
  "00000:0222 00033:1012 00303:1120 03030:1120 03300:1012",
  "00000:0222 00033:1012 00303:1120 03030:1120 30330:0111",
  "00000:0222 00033:1012 00303:1120 03300:1012 30330:0111",
  "00000:0222 00033:1012 00303:1120 03330:0111 33003:0111",
  "00000:0222 00033:1012 03300:1012 30303:0111 33030:0111",
  "00000:1113 00033:0121 00303:1201 00330:2011 03003:2011",
  "00000:1113 00033:0121 00303:1201 03030:1201 03300:0121",
  "00003:0122 00030:1202 00300:2012 00333:1110 03003:2101",
  "00003:0122 00030:1202 00300:2012 03003:2101 03030:1021",
  "00003:0122 00030:1202 00303:2101 00330:1021 03033:1110",
  "00003:0122 00030:1202 00303:2101 00330:1021 03300:0211",
  "00003:0122 00030:1202 00303:2101 03033:1110 03300:0211",
  "00003:0122 00030:1202 00330:1021 03033:1110 03300:0211",
  "00003:0122 00033:2101 00330:0211 03030:1021 03303:1110",
  "00003:0122 00330:0211 03030:1012 03303:1101 30033:1101",
  "00003:0122 00330:0211 03030:1012 03303:1101 30300:1012",
  "00003:0122 00330:0211 03030:1012 03303:1101 33000:0211",
  "00003:0122 00330:0211 03030:1012 30300:1012 33000:0211",
  "00003:0122 00330:0211 03033:1101 30303:1101 33000:0211",
  "00003:0122 00330:1012 03033:1101 30303:1101 33000:1012",
  "00033:0112 00303:1120 00330:2101 03003:2101 03030:1120",
  "00033:0112 00303:1120 03030:1120 03300:0112 30330:1011",
  "00033:0112 00303:1120 03030:1120 30330:1011 33003:1011",
  "00033:0112 00303:1120 03300:0112 30330:1011 33003:1011"]

/-- Entry `(i, j)` of a class line `"fffff:aaaa fffff:aaaa ..."` (five rows). -/
def entry (line : String) (i : Fin 5) (j : Fin 17) : ℕ :=
  let row := ((line.splitOn " ").getD i.val "").replace ":" ""
  let k := if j.val < 5 then j.val else 5 + (j.val - 5) / 3
  ((row.toList.getD k '0').toNat - '0'.toNat)

/-- The `5 × 17` block of class `c`. -/
def K (c : ℕ) : Fin 5 → Fin 17 → ℕ := entry (classes.getD c "")

/-- The action of `t` on the `17` column orbits: fixed on `0..4`, the cycle `r ↦ r + 1 (mod 3)` on
each block `5 + 3k + r`. -/
def colPerm (j : Fin 17) : Fin 17 :=
  if h : j.val < 5 then j
  else ⟨5 + 3 * ((j.val - 5) / 3) + ((j.val - 5) % 3 + 1) % 3, by omega⟩

/-! ## The finite problem -/

/-- The conditions of `partlift.py` (rows `0..4` known, all columns). -/
structure Core (K : Fin 5 → Fin 17 → ℕ) (S : Fin 5 → Fin 17 → Finset (ZMod 19)) : Prop where
  zero_notMem : ∀ i j, (0 : ZMod 19) ∉ S i j
  card : ∀ i j, (S i j).card = K i j
  row : ∀ i (x : ZMod 19), x ≠ 0 → ∃! j, x ∈ S i j
  col : ∀ j (x : ZMod 19) i i', x ∈ S i j → x ∈ S i' j → i = i'
  rowDiff : ∀ i k (d : ZMod 19), d ≠ 0 →
    ∃! p : Fin 17 × ZMod 19, p.2 ∈ S i p.1 ∧ p.2 - d ∈ S k p.1
  colDiff : ∀ j j' (d : ZMod 19), d ≠ 0 → ∀ p q : Fin 5 × ZMod 19,
    (p.2 ∈ S p.1 j ∧ p.2 - d ∈ S p.1 j') → (q.2 ∈ S q.1 j ∧ q.2 - d ∈ S q.1 j') → p = q
  sym : ∀ i j (x : ZMod 19), x ∈ S i j ↔ 7 * x ∈ S i (colPerm j)

/-- The first column with a nonzero entry in row `0`. -/
def j0 (K : Fin 5 → Fin 17 → ℕ) : Option (Fin 17) :=
  (List.finRange 17).find? fun j => decide (0 < K 0 j)

/-- `Core` plus the normalization `1 ∈ S_{0, j₀}` (the unit clause of `partlift.py`). -/
def Lift (K : Fin 5 → Fin 17 → ℕ) (S : Fin 5 → Fin 17 → Finset (ZMod 19)) : Prop :=
  Core K S ∧ ∀ j, j0 K = some j → (1 : ZMod 19) ∈ S 0 j

/-! ## The normalization is no loss -/

instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- Scaling every entry by `u`. -/
def scale (u : ZMod 19) (S : Fin 5 → Fin 17 → Finset (ZMod 19)) :
    Fin 5 → Fin 17 → Finset (ZMod 19) :=
  fun i j => (S i j).image (u * ·)

lemma mem_scale {u : ZMod 19} (hu : u ≠ 0) {S : Fin 5 → Fin 17 → Finset (ZMod 19)} {i j}
    {y : ZMod 19} : y ∈ scale u S i j ↔ u⁻¹ * y ∈ S i j := by
  simp only [scale, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  · intro h
    exact ⟨_, h, by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]⟩

theorem core_scale {K S} (h : Core K S) {u : ZMod 19} (hu : u ≠ 0) : Core K (scale u S) where
  zero_notMem i j := by
    rw [mem_scale hu, mul_zero]; exact h.zero_notMem i j
  card i j := by
    rw [scale, Finset.card_image_of_injective _ (mul_right_injective₀ hu)]; exact h.card i j
  row i x hx := by
    obtain ⟨j, hj, hu'⟩ := h.row i (u⁻¹ * x) (mul_ne_zero (inv_ne_zero hu) hx)
    exact ⟨j, (mem_scale hu).2 hj, fun j' hj' => hu' j' ((mem_scale hu).1 hj')⟩
  col j x i i' hi hi' := h.col j _ i i' ((mem_scale hu).1 hi) ((mem_scale hu).1 hi')
  rowDiff i k d hd := by
    obtain ⟨⟨j, x⟩, hx, hu'⟩ := h.rowDiff i k (u⁻¹ * d) (mul_ne_zero (inv_ne_zero hu) hd)
    refine ⟨⟨j, u * x⟩, ?_, ?_⟩
    · simp only [mem_scale hu]
      refine ⟨by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]; exact hx.1, ?_⟩
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]; exact hx.2
    · rintro ⟨j', y⟩ ⟨hy1, hy2⟩
      rw [mem_scale hu] at hy1 hy2
      rw [mul_sub] at hy2
      have := hu' ⟨j', u⁻¹ * y⟩ ⟨hy1, hy2⟩
      simp only [Prod.mk.injEq] at this ⊢
      refine ⟨this.1, ?_⟩
      rw [← this.2, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  colDiff j j' d hd p q hp hq := by
    rw [mem_scale hu, mem_scale hu, mul_sub] at hp hq
    have := h.colDiff j j' (u⁻¹ * d) (mul_ne_zero (inv_ne_zero hu) hd)
      ⟨p.1, u⁻¹ * p.2⟩ ⟨q.1, u⁻¹ * q.2⟩ hp hq
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (mul_left_cancel₀ (inv_ne_zero hu) this.2)
  sym i j x := by
    rw [mem_scale hu, mem_scale hu, h.sym i j, mul_left_comm]

/-- Every solution of `Core` can be normalized: some multiple satisfies `Lift`. -/
theorem exists_lift_of_core {K S} (h : Core K S) : ∃ S', Lift K S' := by
  obtain ⟨j, hj, -⟩ := h.row 0 1 one_ne_zero
  have hK : 0 < K 0 j := by
    rw [← h.card]; exact Finset.card_pos.2 ⟨1, hj⟩
  obtain ⟨j1, hj1⟩ : ∃ j1, j0 K = some j1 := by
    cases e : j0 K with
    | some j1 => exact ⟨j1, rfl⟩
    | none =>
      rw [j0, List.find?_eq_none] at e
      exact absurd (decide_eq_true hK) (e j (List.mem_finRange j))
  have hK1 : 0 < K 0 j1 := by
    have := List.find?_some hj1
    simpa using this
  rw [← h.card] at hK1
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hK1
  have hx0 : x ≠ 0 := fun e => h.zero_notMem 0 j1 (e ▸ hx)
  refine ⟨scale x⁻¹ S, core_scale h (inv_ne_zero hx0), fun j' hj' => ?_⟩
  rw [hj1, Option.some.injEq] at hj'
  subst hj'
  rw [mem_scale (inv_ne_zero hx0), inv_inv, mul_one]; exact hx

/-! ## From an accepted certificate to non-existence -/

/-- **Hypothesis (gap)**: the CNF `cnf` encodes `Lift K`, in the direction needed for UNSAT:
every normalized lift yields a satisfying assignment. For the `49` classes, `cnf` is
`parseDimacs` of `agents/o57/runA/c<c>.cnf` (written by `partlift.py`); this is not proved in
Lean. -/
def EncodingHyp (K : Fin 5 → Fin 17 → ℕ) (cnf : CNF Nat) : Prop :=
  ∀ S, Lift K S → ∃ a : Nat → Bool, cnf.eval a = true

theorem no_lift_of_check {K cnf lrat} (hE : EncodingHyp K cnf)
    (hc : checkBytes cnf lrat = true) : ¬ ∃ S, Lift K S := by
  rintro ⟨S, hS⟩
  obtain ⟨a, ha⟩ := hE S hS
  have := unsat_of_checkBytes cnf lrat hc a
  rw [ha] at this; exact Bool.noConfusion this

/-- The computer part of Proposition `o57` for one class, modulo `EncodingHyp`: an LRAT proof
accepted by the core checker excludes every lift, normalized or not. -/
theorem no_core_of_check {K cnf lrat} (hE : EncodingHyp K cnf)
    (hc : checkBytes cnf lrat = true) : ¬ ∃ S, Core K S :=
  fun ⟨_, hS⟩ => no_lift_of_check hE hc (exists_lift_of_core hS)

/-- The statement certified by the `49` runs of `scripts/O57Check.lean` (all classes, modulo the
encoding hypothesis for each class's CNF `cnf c`). -/
theorem no_core_all (cnf : ℕ → CNF Nat) (lrat : ℕ → ByteArray)
    (hE : ∀ c < 49, EncodingHyp (K c) (cnf c))
    (hc : ∀ c < 49, checkBytes (cnf c) (lrat c) = true) :
    ∀ c < 49, ¬ ∃ S, Core (K c) S := fun c h => no_core_of_check (hE c h) (hc c h)

/-! Sanity checks on the data (evaluated by the kernel-free `decide` on small terms). -/

example : classes.length = 49 := by decide

end Plane18.Cert.O57
