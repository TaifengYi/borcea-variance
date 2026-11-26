import Borcea.MiddlePanelTables

namespace Borcea.LowDegreeCover.MiddlePanels
open FiniteExclusions FiniteCells UniformBoxes

def ratio (n : ℤ) (d : ℕ) : ℚ := (n:ℚ)/(d:ℚ)

def criticalCode (i side : ℕ) : CriticalKind :=
  if i=0 then .none else if i≤160 then
    .first ⟨(i-1)%160,Nat.mod_lt _ (by decide)⟩ ⟨side%2,Nat.mod_lt _ (by decide)⟩
  else .tail ⟨(i-161)%64,Nat.mod_lt _ (by decide)⟩ ⟨side%2,Nat.mod_lt _ (by decide)⟩

private def signedCode (n : ℕ) : ℤ :=
  if n%2=0 then (n/2:ℕ) else -(((n+1)/2:ℕ):ℤ)

def packedWitness (n : ℕ) : Row :=
  let field := fun (offset width : ℕ) => (n >>> offset) % (2^width)
  let which := field 0 2
  let kind := field 2 2
  let idx := field 4 16
  let log := if kind=0 then LogKind.wide else if kind=1 then .jensen idx else .ordinary idx
  let rule := if which=0 then Rule.feasible else if which=1 then .loss else if which=2 then .signed else
    .panel (field 110 10) (field 120 512) ⟨signedCode (field 632 64),signedCode (field 696 64),
      signedCode (field 760 64),field 824 64,field 888 64,field 952 64,field 1016 64⟩
  ⟨rule,log,field 20 16,criticalCode (field 36 8) (field 44 1),
    ratio (signedCode (field 45 32)) (2^16),ratio (signedCode (field 77 32)) (2^16)⟩

open Lean Elab Term Meta in
private def quotient (n : ℤ) (d : ℕ) : Expr :=
  mkApp2 (Lean.mkConst ``ratio) (mkIntLit n) (mkNatLit d)

open Lean Elab Term Meta in
elab "middleLogs% " chunks:str+ : term => do
  let mut entries := #[]
  for chunk in chunks do
    for t in chunk.getString.splitOn " " do
      let [x,l] := (t.splitOn ",").filterMap String.toInt? | throwError "invalid log row"
      entries := entries.push (mkApp2 (Lean.mkConst ``LogEntry.mk) (quotient x (2^32)) (quotient l (2^16)))
  mkArrayLit (Lean.mkConst ``LogEntry) entries.toList

open Lean Elab Term Meta in
elab "middleRows% " chunks:str+ : term => do
  let mut entries := #[]
  for chunk in chunks do
    for t in chunk.getString.splitOn " " do
      let k::kind::idx::li::crit::side::J::K::rest := (t.splitOn ",").filterMap String.toInt?
        | throwError "invalid middle box"
      let lit := fun (z : ℤ) => mkNatLit z.toNat
      let rule ← match k with
        | 0 => pure (Lean.mkConst ``Rule.feasible)
        | 1 => pure (Lean.mkConst ``Rule.loss)
        | 2 => pure (Lean.mkConst ``Rule.signed)
        | _ => do
          let [N,mask,a,b,c,d,u,v,w] := rest | throwError "invalid grid row"
          let g := mkAppN (Lean.mkConst ``SmallGrid.Coefficients.mk)
            #[mkIntLit a,mkIntLit b,mkIntLit c,lit d,lit u,lit v,lit w]
          pure (mkApp3 (Lean.mkConst ``Rule.panel) (lit N) (lit mask) g)
      let log := match kind with
        | 0 => Lean.mkConst ``LogKind.wide
        | 1 => mkApp (Lean.mkConst ``LogKind.jensen) (lit idx)
        | _ => mkApp (Lean.mkConst ``LogKind.ordinary) (lit idx)
      entries := entries.push (mkAppN (Lean.mkConst ``Row.mk) #[rule,log,lit li,
        mkApp2 (Lean.mkConst ``criticalCode) (lit crit) (lit side),quotient J (2^16),quotient K (2^16)])
  mkArrayLit (Lean.mkConst ``Row) entries.toList

open Lean Elab Term in
private def ray (s : String) : TermElabM Expr := do
  let mut stack : List Expr := []
  for token in s.splitOn " " do
    if token="*" then
      let r::l::more := stack | throwError "invalid ray branch"
      stack := mkApp2 (Lean.mkConst ``OrdinaryRays.Certificate.split) l r :: more
    else
      let [h,v,r,sign] := (token.splitOn ",").filterMap String.toInt? | throwError "invalid ray leaf"
      let t := mkApp4 (Lean.mkConst ``OrdinaryRays.Tangents.mk) (quotient h (2^20)) (quotient v (2^20))
        (quotient r (2^20)) (Lean.mkConst (if sign=0 then ``Bool.false else ``Bool.true))
      stack := mkApp (Lean.mkConst ``OrdinaryRays.Certificate.terminal) t :: stack
  let [r] := stack | throwError "unfinished ray tree"
  return r

open Lean Elab Term in
elab "middleOrdinary% " row:str positive:str negative:str : term => do
  let [k,d,L,C,al,ah,lo,m] := (row.getString.splitOn ",").filterMap String.toInt?
    | throwError "invalid ordinary row"
  let dy := fun x => quotient x (2^16)
  let p := mkAppN (Lean.mkConst ``OrdinaryRays.Profile.mk) #[mkNatLit 11,mkNatLit 7,dy k,dy d,dy L,
    quotient C (10^10),mkApp2 (Lean.mkConst ``Interval.mk) (dy al) (dy ah)]
  return mkAppN (Lean.mkConst ``UniformInverseRows.Row.mk) #[p,quotient lo (2^20),dy m,mkConst ``Bool.false,
    ← ray positive.getString,← ray negative.getString]

end Borcea.LowDegreeCover.MiddlePanels
