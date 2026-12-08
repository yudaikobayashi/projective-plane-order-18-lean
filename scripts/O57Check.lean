import Plane18.Cert.O57

/-!
Runs the LRAT check of `Plane18.Cert.O57.checkBytes` on one class of Proposition `o57`.

usage: `lake env lean --run scripts/O57Check.lean <class> <cnf> <lrat>`

Prints `class <c> rows18=<b> clauses=<n> lrat_bytes=<m> parse_ms=.. check_ms=.. result=<true|false>`.
`rows18` checks that every row of `K c` sums to `18` (the data copied into Lean).
-/

open Plane18.Cert

def main (args : List String) : IO UInt32 := do
  match args with
  | [c, cnfPath, lratPath] =>
    let c := c.toNat!
    let rows18 := (List.finRange 5).all fun i =>
      ((List.finRange 17).map fun j => O57.K c i j).sum == 18
    let t0 ← IO.monoMsNow
    let cnf := parseDimacs (← IO.FS.readFile cnfPath)
    let n := cnf.clauses.size
    let t1 ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile lratPath
    let ok := O57.checkBytes cnf bytes
    let t2 ← IO.monoMsNow
    IO.println s!"class {c} rows18={rows18} clauses={n} lrat_bytes={bytes.size} parse_ms={t1 - t0} check_ms={t2 - t1} result={ok}"
    return if ok && rows18 then 0 else 1
  | _ => IO.eprintln "usage: O57Check <class> <cnf> <lrat>"; return 2
