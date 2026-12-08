import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Tactic.BVDecide.Reflect

/-!
# LRAT certificates for CNF formulas

A thin bridge to the LRAT checker of Lean core (`Std.Tactic.BVDecide.LRAT.check`, proved sound in
core as `LRAT.check_sound` / `Reflect.verifyCert_correct`).

* `parseDimacs` reads DIMACS text into `Std.Sat.CNF Nat`. It is not trusted: the theorems below talk
  about its output. DIMACS variable `v` becomes atom `v - 1`, matching the core checker, which reads
  the LRAT literal `±v` as atom `v - 1`.
* `unsat_of_checkFiles`: if the checker accepts an LRAT proof (text or binary) for the parsed CNF, the
  parsed CNF is unsatisfiable.

The checker is defined by well-founded recursion and is not reducible by the kernel; a check is
discharged by `native_decide` (axiom `Lean.ofReduceBool`, i.e. trust in compiled code), as in
`bv_decide`. Measured (CaDiCaL 3.0.1 from the toolchain, `--lrat=true`): 11 350 steps in 16 ms,
580 069 steps in 5.6 s.

For a mathematical statement the CNF should be produced by a Lean encoder whose correctness is
proved (an object gives a satisfying assignment); the DIMACS parser is for comparing that encoder
with an external one.
-/

open Std.Sat Std.Tactic.BVDecide

namespace Plane18.Cert

/-- A clause from DIMACS literals (`v ↦ (v.natAbs - 1, 0 < v)`). -/
def clauseOfInts (xs : List Int) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals (xs.map fun i => (i.natAbs - 1, decide (0 < i)))

/-- Minimal DIMACS parser: comment and header lines are skipped, `0` ends a clause. -/
def parseDimacs (s : String) : CNF Nat := Id.run do
  let mut cls : Array (CNF.Clause Nat) := #[]
  let mut cur : List Int := []
  for line in s.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "c" || line.startsWith "p" then continue
    for tok in line.split (fun c => c == ' ' || c == '\t') do
      let tok := tok.toString
      if tok.isEmpty then continue
      match tok.toInt? with
      | some 0 => cls := cls.push (clauseOfInts cur.reverse); cur := []
      | some i => cur := i :: cur
      | none => pure ()
  return ⟨cls⟩

/-- Check an LRAT proof (as a string, text or binary format) against a CNF. -/
def checkCnf (cnf : CNF Nat) (lrat : String) : Bool :=
  Reflect.verifyCert cnf lrat

/-- Check an LRAT proof against DIMACS text. -/
def checkFiles (cnf lrat : String) : Bool :=
  checkCnf (parseDimacs cnf) lrat

theorem unsat_of_checkCnf (cnf : CNF Nat) (lrat : String) (h : checkCnf cnf lrat = true) :
    cnf.Unsat :=
  Reflect.verifyCert_correct _ _ h

theorem unsat_of_checkFiles (cnf lrat : String) (h : checkFiles cnf lrat = true) :
    (parseDimacs cnf).Unsat :=
  unsat_of_checkCnf _ _ h

/-- The form used downstream: no assignment satisfies a checked CNF. -/
theorem eval_eq_false_of_checkCnf (cnf : CNF Nat) (lrat : String)
    (h : checkCnf cnf lrat = true) (a : Nat → Bool) : cnf.eval a = false :=
  unsat_of_checkCnf cnf lrat h a

/-! Regression test: pigeonhole 4 → 3, LRAT from CaDiCaL. -/

/-- PHP(4,3) in DIMACS: variable `3p + h + 1` = pigeon `p` in hole `h`. -/
def php43 : String :=
  "p cnf 12 22\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n" ++
  "-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n" ++
  "-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

/-- CaDiCaL's LRAT proof for `php43`. -/
def php43Lrat : String :=
  "23 -11 -12 0 22 19 13 16 1 3 6 0\n24 -7 -12 0 21 19 6 8 1 2 11 0\n" ++
  "25 -12 0 19 21 22 24 3 12 14 1 2 5 0\n26 -8 0 25 12 14 16 4 7 9 1 2 17 0\n" ++
  "27 -7 0 25 6 8 10 4 13 15 1 2 17 0\n28 9 0 27 26 3 0\n29 -3 0 28 18 0\n30 -6 0 28 20 0\n" ++
  "31 -1 0 30 25 5 7 2 4 15 0\n32 2 0 31 29 1 0\n33 -5 0 32 11 0\n34 -11 0 32 13 0\n" ++
  "35 4 0 33 30 2 0\n36 10 0 34 25 4 0\n37 0 35 36 9 0\n"

example : (parseDimacs php43).Unsat :=
  unsat_of_checkFiles _ php43Lrat (by native_decide)

/-- Negative control: without the final empty clause the proof is rejected. -/
example : checkFiles php43 (php43Lrat.replace "37 0 35 36 9 0\n" "") = false := by native_decide

end Plane18.Cert
