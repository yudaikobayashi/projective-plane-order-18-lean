import Mathlib
import Plane18.Partial.Order19.LiftCNF

/-!
# Lemma F' (configuration F, positional version), order-19 lifts

Notes: `plane11-work/code18/theory/o19small/NOTES.md` §2 (`lemmaF.py`, `cnf/F_full.cnf`, DRAT
verified by `drat-trim`), `theory/lean19R/NOTES.md`.

The configuration (rows `ℓ, p, r, r', t, s` = `0..5`, columns `m₁, m₂, m₃` = `0, 1, 2`):
`(ℓ,m₁) = 4`, `(r,m₁) = (r',m₁) = (t,m₁) = 2` (column `m₁ = [4,2,2,2]`), column
`m₂ = [3,3,3]` on rows `ℓ, p, s`, column `m₃ = [3,3,3]` on rows `r, r', s`, so row `ℓ = [4,3]`.
Nothing is assumed about other cells of these lines.

**Lemma F'**: there are no `10` subsets of `ℤ₁₉^×` of these sizes that are disjoint along rows and
columns, satisfy R1 on `ℓ, m₁, m₂, m₃`, and whose cross differences of every row pair and every
column pair occur at most once (`layoutF.Valid`, see `LiftCNF`).

`lemmaFp_of_check`: an LRAT proof accepted by the LRAT checker of Lean core for the CNF
`encodeF = encode layoutF [((ℓ,m₁), 1)]` (written and proved sound in Lean, `LiftCNF.sat_encode`)
implies Lemma F'. The check itself is run by `scripts/Order19FpCheck.lean` (compiled code of the
same `checkBytes` and `encodeF`); the certificate (CaDiCaL LRAT, about a gigabyte) is not in the
repository. See `theory/lean19R/NOTES.md` for the run.
-/

namespace Plane18.Order19.LiftCNF

/-- The ten cells of configuration F': `(row, column, size)`. -/
def cellsF : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 4), (0, 1, 3), (1, 1, 3), (2, 0, 2), (2, 2, 3), (3, 0, 2), (3, 2, 3), (4, 0, 2),
    (5, 1, 3), (5, 2, 3)]

/-- The layout of Lemma F': R1 on row `ℓ` and on the three columns. -/
def layoutF : Layout where
  n := 10
  row c := (cellsF.getD c.val (0, 0, 0)).1
  col c := (cellsF.getD c.val (0, 0, 0)).2.1
  size c := (cellsF.getD c.val (0, 0, 0)).2.2
  r1 := [(true, 0), (false, 0), (false, 1), (false, 2)]

theorem layoutF_inj : layoutF.Inj := by
  unfold Layout.Inj; decide

/-- The CNF of Lemma F' (normalisation `1 ∈ S (ℓ, m₁)`). -/
def encodeF : Std.Sat.CNF Nat := encode layoutF [(⟨0, by decide⟩, 1)]

/-- **Lemma F'**, modulo the run of the LRAT checker: if the checker of Lean core accepts `lrat`
for `encodeF`, the configuration F' has no realisation. -/
theorem lemmaFp_of_check {lrat : ByteArray} (h : checkBytes encodeF lrat = true) :
    ¬ ∃ S, layoutF.Valid S :=
  no_valid_of_check_unit layoutF_inj ⟨0, by decide⟩ (by decide) h

/-- The sizes are those of F' (sanity check on the data). -/
example : (List.finRange 10).map layoutF.size = [4, 3, 3, 2, 3, 2, 3, 2, 3, 3] := by decide

end Plane18.Order19.LiftCNF
