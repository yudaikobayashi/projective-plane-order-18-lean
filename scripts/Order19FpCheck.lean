import Plane18.Partial.Order19.LemmaFp

/-!
Lemma F' (`Plane18/Partial/Order19/LemmaFp.lean`).

* `lake env lean --run scripts/Order19FpCheck.lean dump <out.cnf>`: writes `encodeF` as DIMACS
  (`Std.Sat.CNF.dimacs`: atom `v` is DIMACS variable `v + 1`, clauses in the order of `encodeF`).
* `... dumpctl <out.cnf>`: the control (R1 only on `m₂, m₃`), expected satisfiable.
* `lake env lean --run scripts/Order19FpCheck.lean check <lrat>`: runs `checkBytes encodeF` on the
  LRAT proof (text or binary), prints `result=<true|false>`.
-/

open Plane18.Order19.LiftCNF

/-- Control: R1 only on the columns `m₂, m₃` (satisfiable according to `o19small` §2). -/
def encodeCtl : Std.Sat.CNF Nat :=
  encode { layoutF with r1 := [(false, 1), (false, 2)] } [(⟨0, by decide⟩, 1)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dump", out] =>
    let cnf := encodeF
    IO.FS.writeFile out (Std.Sat.CNF.dimacs cnf)
    IO.println s!"clauses={cnf.clauses.size}"
    return 0
  | ["dumpctl", out] =>
    IO.FS.writeFile out (Std.Sat.CNF.dimacs encodeCtl)
    return 0
  | ["check", lratPath] =>
    let t0 ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile lratPath
    let ok := checkBytes encodeF bytes
    let t1 ← IO.monoMsNow
    IO.println s!"clauses={encodeF.clauses.size} lrat_bytes={bytes.size} check_ms={t1 - t0} result={ok}"
    return if ok then 0 else 1
  | _ => IO.eprintln "usage: Order19FpCheck (dump <out.cnf> | check <lrat>)"; return 2
