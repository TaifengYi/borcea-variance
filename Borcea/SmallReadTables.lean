import Borcea.SmallSupportTables
import Borcea.SmallFastLog

namespace Borcea.LowDegreeCover.ReadTables
open FiniteExclusions

private def rational (s : String) : IO ℚ := do
  match s.splitOn "/" with
  | [a,b] =>
    let some v := a.toInt? | throw <| IO.userError "Invalid numerator"
    let some d := b.toNat? | throw <| IO.userError "Invalid denominator"
    if d=0 then throw <| IO.userError "Zero denominator"
    return (v:ℚ)/d
  | _ => throw <| IO.userError "Expected a rational"

private def pairs (s : String) : IO (Array (ℚ × ℚ)) := do
  let xs ← (s.splitOn "|").mapM fun item => do
    match item.splitOn "," with
    | [u,v] => return (← rational u, ← rational v)
    | _ => throw <| IO.userError "Expected two rationals"
  return xs.toArray

private def energy (n : ℕ) (p : ℚ × ℚ) : DegreeEnergyRow n :=
  if h : VarianceScan.slabCap n p.1 (VarianceScan.ordinaryCap n) ≤ p.2 then ⟨p.1,p.2,h⟩
  else ⟨p.1,_,le_rfl⟩

private def log (p : ℚ × ℚ) : LogRow :=
  if h : Support.fastLogUpperOK p.1 p.2 = true then
    ⟨p.1,p.2,by rwa [Support.fastLogUpperOK_eq] at h⟩
  else ⟨1,0,by decide +kernel⟩

private def power (p : ℚ × ℚ) : PowerRow :=
  if h : 0 ≤ p.2 ∧ p.2^7 ≤ p.1^11 then ⟨p.1,p.2,h.1,h.2⟩
  else ⟨0,0,by decide,by decide⟩

def guardedEnergy (n : ℕ) (p : ℚ × ℚ) : DegreeEnergyRow n := energy n p
def guardedLog (p : ℚ × ℚ) : LogRow := log p
def guardedPower (p : ℚ × ℚ) : PowerRow := power p

private def lookup {α : Type} (xs : Array α) (otherwise : α) (i : ℕ) : α :=
  xs[i]?.getD (xs.back?.getD otherwise)

/-- Read proposal inputs through the same numerical guards required by the theorem.
    The proof-producing replay uses its published, static tables. -/
def read (n : ℕ) (file : System.FilePath) : IO (SmallTables n) := do
  let lines ← IO.FS.lines file
  if lines.size ≠ 7 then throw <| IO.userError "Expected seven scalar tables"
  let energies := (← pairs lines[0]!).map (energy n)
  let logs := (← pairs lines[1]!).map log
  let powers := (← pairs lines[2]!).map power
  let paths ← (lines[3]!.splitOn "|").mapM fun item => do
    if item.isEmpty then return []
    (item.splitOn ",").mapM fun x => match x.toNat? with
      | some i => pure i
      | none => throw <| IO.userError "Invalid support row number"
  let masses := (← (lines[4]!.splitOn "|").mapM rational).toArray
  let factors := (← (lines[5]!.splitOn "|").mapM rational).toArray
  let logN ← rational lines[6]!
  if h : Support.fastLogUpperOK (1/(n:ℚ)) (-logN) = true then
    return ⟨⟨lookup energies (energy n (0,0)),lookup logs (log (1,0)),lookup powers (power (0,0)),
      logN,by rwa [Support.fastLogUpperOK_eq] at h⟩,lookup paths.toArray [],
      lookup masses 0,lookup factors 0⟩
  else throw <| IO.userError "Invalid degree logarithm"

end Borcea.LowDegreeCover.ReadTables
