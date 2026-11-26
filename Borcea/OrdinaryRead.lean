import Borcea.DeferredFastOrdinaryRows

namespace Borcea.LowDegreeCover.OrdinaryRead

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

private abbrev Parse := StateT (List String) (Except String)

private def next : Parse String := do
  match ← get with
  | [] => throw "unexpected end of ordinary certificate"
  | head :: rest => set rest; return head

private def natural : Parse ℕ := do
  let s ← next
  match s.toNat? with
  | some n => pure n
  | none => throw ("invalid natural " ++ s)

private def rational : Parse ℚ := do
  let s ← next
  match s.splitOn "/" with
  | [a] =>
    match a.toInt? with
    | some z => pure (z : ℚ)
    | none => throw ("invalid integer " ++ s)
  | [a,b] =>
    match a.toInt?, b.toNat? with
    | some z, some (d+1) => pure ((z : ℚ) / (d+1 : ℕ))
    | _,_ => throw ("invalid fraction " ++ s)
  | _ => throw ("invalid fraction " ++ s)

private def profile : Parse TraceProfile := do
  return ⟨⟨← natural, ← natural, ← rational, ← rational, ← rational, ← rational,
    ⟨← rational, ← rational⟩⟩, ← rational, ← rational, ← natural⟩

private partial def ray : Parse OrdinaryRays.Certificate := do
  match ← next with
  | "split" => return .split (← ray) (← ray)
  | "terminal" =>
    let a ← rational
    let b ← rational
    let r ← rational
    match ← next with
    | "true" => return .terminal ⟨a,b,r,true⟩
    | "false" => return .terminal ⟨a,b,r,false⟩
    | _ => throw "invalid ray orientation"
  | _ => throw "invalid ray certificate"

private def endpoint : Parse Endpoint := do
  return ⟨← rational, ← rational, ← rational, ← rational, ← rational⟩

private partial def angle : Parse Arc := do
  match ← next with
  | "ends" => return .ends (← endpoint) (← endpoint)
  | "split" => return .split (← angle) (← angle)
  | _ => throw "invalid angular certificate"

private def sqWitness : Parse SquareWitness := do return ⟨← rational, ← rational, ← rational⟩
private def enclosure : Parse Guard := do return ⟨← rational, ← rational, ← sqWitness, ← sqWitness⟩

private partial def radial : Parse RadialCover := do
  match ← next with
  | "empty" => return .empty (← enclosure)
  | "full" => return .full (← angle)
  | "guarded" => return .guarded (← enclosure) (← angle)
  | "split" => return .split (← radial) (← radial)
  | _ => throw "invalid radial certificate"

inductive Data where
  | rays (p : TraceProfile) (pos neg : OrdinaryRays.Certificate)
  | angular (p : TraceProfile) (cert : RadialCover)

private def record : Parse (ℕ × Data) := do
  let id ← natural
  let p ← profile
  match ← next with
  | "rays" => return (id, .rays p (← ray) (← ray))
  | "angular" => return (id, .angular p (← radial))
  | _ => throw "invalid ordinary record"

/-- Decode the closed source term used by the executable reader and compact row syntax. -/
def decode (line : String) : Except String (ℕ × Data) := do
  let (r,tail) ← record.run (line.splitOn " ")
  if tail.isEmpty then return r else throw "extra tokens in ordinary certificate"

private def Data.check (dom : Interval) : Data → Option (OrdinaryRow dom)
  | .rays p l r => DeferredFastOrdinaryRows.rays p dom l r
  | .angular p c => DeferredFastOrdinaryRows.angular p dom c

/-- Read closed certificates and retain the physical evidence for every admitted row. -/
def load {n : ℕ} (base : OrdinaryTable n) (file : System.FilePath) : IO (OrdinaryTable n) := do
  let mut values : Std.HashMap ℕ (OrdinaryRow base.domain) := {}
  for line in ← IO.FS.lines file do
    match decode line with
    | .ok (id,data) =>
      match data.check base.domain with
      | some accepted => values := values.insert id accepted
      | none => throw (IO.userError s!"ordinary row {id} failed its proof check")
    | .error s => throw (IO.userError s)
  return {base with getRow := fun id => values[id]?}

end Borcea.LowDegreeCover.OrdinaryRead
