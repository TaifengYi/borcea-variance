import Borcea.MiddlePanelSyntax

namespace Borcea.LowDegreeCover.MiddlePanels.Runtime
open FiniteExclusions FiniteCells UniformBoxes FastCover

def ints (s : String) : List ℤ := (s.splitOn ",").filterMap String.toInt?
def dy (i : ℤ) : ℚ := ratio i (2^16)

def ray (line : String) : IO OrdinaryRays.Certificate := do
  let mut stack : List OrdinaryRays.Certificate := []
  for x in line.splitOn " " do
    if x="*" then
      let r::l::tail := stack | throw (IO.userError "ray branch")
      stack := .split l r :: tail
    else
      let [h,l,r,b] := ints x | throw (IO.userError "ray endpoint")
      stack := .terminal ⟨ratio h (2^20),ratio l (2^20),ratio r (2^20),b≠0⟩ :: stack
  let [r] := stack | throw (IO.userError "ray finish")
  return r

def ordinary (x p q : String) : IO UniformInverseRows.Row := do
  let [k,d,L,C,al,ah,lo,m] := ints x | throw (IO.userError "ordinary profile")
  return ⟨⟨11,7,dy k,dy d,dy L,ratio C (10^10),⟨dy al,dy ah⟩⟩,ratio lo (2^20),dy m,false,←ray p,←ray q⟩

def row (line : String) : IO Row := do
  let mode::kind::idx::li::crit::side::J::K::rest := ints line | throw (IO.userError "row")
  let rule ← match mode with
    | 0 => pure Rule.feasible
    | 1 => pure Rule.loss
    | 2 => pure Rule.signed
    | _ => do
      let [N,mask,a,b,c,d,u,v,w] := rest | throw (IO.userError "panel coefficients")
      pure (.panel N.toNat mask.toNat ⟨a,b,c,d.toNat,u.toNat,v.toNat,w.toNat⟩)
  let log := if kind=0 then LogKind.wide else if kind=1 then .jensen idx.toNat else .ordinary idx.toNat
  return ⟨rule,log,li.toNat,criticalCode crit.toNat side.toNat,dy J,dy K⟩

def tree (line : String) : IO Tree := do
  let mut stack : List Tree := []
  for x in line.splitOn " " do
    if let some i := x.toNat? then stack := .leaf i :: stack
    else
      let r::l::tail := stack | throw (IO.userError "cover branch")
      let d := if x="a" then Axis.a else if x="r" then .r else .s
      stack := .split d l r :: tail
  let [r] := stack | throw (IO.userError "cover finish")
  return r

def reason (s : Stage) (rows : RowBank) (logs : ℕ→LogRow) (c : Cell) (w : Row) : String := Id.run do
  let m := s.degree-1
  let b := c.box
  let lc := (logs w.logEndpoint).cap
  let D := scatterCap b lc w.meanLog
  let R := realCap b s.critical w.meanLog D (critFloor m b w.critical)
  let H := phaseFloor b s.critical R
  let logOK := logCheck m b s.ordinary s.critical s.logN w.meanLog rows logs w.logKind
  match w.rule with
  | .feasible => return "feasibility"
  | .loss => return s!"loss, log {logOK}"
  | .signed => return s!"signed, log {logOK}"
  | .panel N bits g =>
    let cOK := decide (g.valid m N b.sh H b.betaAA w.factor b.ah)
    let score := w.factor^m+((m:ℚ)/(m+1))*min c.m.hi (2*b.ah)*b.rh*(upperRoot b.sh)^m+
      b.ah^2*SmallGrid.integral g m N bits
    let q := b.ah^2*SmallGrid.integral g m N bits
    return s!"panel, log {logOK}, factor {factorOK m b s.critical H D w.factor}, coefficients {cOK}, score E9 {Int.floor (score*10^9)}, integral E9 {Int.floor (q*10^9)}"

def checkStages (lines : List String) (rows : RowBank) (logs : ℕ→LogRow) : IO Unit := do
  let mut stage : Option Stage := none
  let mut rootCap : ℚ := 0
  let mut entries : Array Region := #[]
  let mut failed := 0
  for line in lines do
    match line.splitOn "|" with
    | ["S",x] =>
      let [n,U,V,l,lo,hi,u0] := ints x | throw (IO.userError "slab header")
      let root : Region := ⟨⟨0,8*2^32⟩,⟨0,2^32⟩,⟨0,2^32⟩,⟨0,hi.toNat*2^16⟩⟩
      stage := some ⟨n.toNat,dy U,dy V,dy l,dy lo,dy hi,root,.one default,.leaf 0,fun _=>default⟩
      rootCap := dy u0
      entries := #[]
      failed := 0
    | ["C",x,y] =>
      let some s := stage | throw (IO.userError "missing slab")
      let [al,ah,rl,rh,sl,sh] := (x.splitOn ",").filterMap String.toNat? | throw (IO.userError "missing rectangle")
      let b : Region := ⟨⟨al,ah⟩,⟨rl,rh⟩,⟨sl,sh⟩,s.root.m⟩
      let w ← row y
      if !accepts (s.degree-1) b.val s.ordinary s.critical s.logN rows logs w then
        if failed<8 then IO.println s!"bad box {entries.size} {reason s rows logs b.val w}"
        failed := failed+1
      entries := entries.push b
    | ["T",x] =>
      let some s := stage | throw (IO.userError "missing cover")
      let geom := FastCover.check (fun j=>(entries[j]?).getD default) (←tree x) s.root
      IO.println s!"{s.degree} {s.lo} boxes {entries.size} failed {failed}, geometry {geom}, guards {s.guards rootCap}"
    | _ => pure ()

def run (path : String) : IO Unit := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let mut src : Array UniformInverseRows.Row := #[]
  let mut ls : Array LogEntry := #[]
  for line in lines do
    match line.splitOn "|" with
    | ["O",x,p,q] => src := src.push (←ordinary x p q)
    | ["L",x] =>
      let [v,l] := ints x | throw (IO.userError "log row")
      ls := ls.push ⟨ratio v (2^32),dy l⟩
    | _ => pure ()
  if hp : 0<src.size then
    if hl : 0<ls.size then
      if ho : ∀ i : Fin src.size, src[i].valid=true then
        if hlog : ∀ i : Fin ls.size, Support.logUpperOK ls[i].x ls[i].cap=true then
          checkStages lines (ordBank src hp ho) (logBank ls hl hlog)
        else
          for i in [:ls.size] do
            if h : i<ls.size then
              if !Support.logUpperOK (ls[i]'h).x (ls[i]'h).cap then IO.println s!"invalid log {i}"
      else
        for i in [:src.size] do
          if h : i<src.size then
            if !(src[i]'h).valid then IO.println s!"invalid ordinary {i}"

end Borcea.LowDegreeCover.MiddlePanels.Runtime

def main (args : List String) : IO Unit := do
  for path in args do
    IO.println path
    Borcea.LowDegreeCover.MiddlePanels.Runtime.run path
