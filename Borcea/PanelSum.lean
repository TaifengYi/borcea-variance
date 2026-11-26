import Init.Data.Nat.Sqrt

/-! Integer-only evaluation of a mesh integral. The physical bridge to the
rational upper bound is in `Borcea.PanelSumSound`. This module imports only
Lean's initialization library so independent arithmetic files stay small. -/
namespace Borcea.PanelSum

def scale : Nat := 1099511627776

structure Coefficients where
  quadraticLinear : Int
  quadraticSquare : Int
  linear : Int
  distance : Nat
  betaWeight : Nat
  linearWeight : Nat
  retainedWeight : Nat
  deriving Inhabited

inductive Profile where
  | beta | linear | retainedBeta | retainedLinear

def pick : Nat → Profile
  | 0 => .beta | 1 => .linear | 2 => .retainedBeta | _ => .retainedLinear

def mulUp (S x y : Nat) : Nat := x*y/S+1

def powNum (S a : Nat) : Nat → Nat → Nat
  | 0, _ => S
  | fuel+1, n => if n=0 then S else
      let p := powNum S a fuel (n/2)
      let q := mulUp S p p
      if n%2=0 then q else mulUp S q a

def power (f : Profile) (x e : Nat) : Nat :=
  match f with
  | .beta | .retainedBeta =>
    let p := powNum scale x (e/2) (e/2)
    if e%2=0 then p else mulUp scale p ((x*scale).sqrt+1)
  | _ => powNum scale x e e

def base (f : Profile) (m : Nat) (g : Coefficients) (j i : Nat) : Nat :=
  let q := ((scale:Int)+g.quadraticLinear*i+g.quadraticSquare*i*i).toNat
  let l := ((scale:Int)+g.linear*i).toNat
  let d := scale-g.distance*(j+1)
  match f with
  | .beta => q
  | .linear => l
  | .retainedBeta => (m*q*scale-d*d)/((m-1)*scale)+1
  | .retainedLinear => (m*l-d)/(m-1)+1

def panel (f : Profile) (g : Coefficients) (m j : Nat) : Nat :=
  let w := match f with
    | .beta => g.betaWeight | .linear => g.linearWeight | _ => g.retainedWeight
  let l := power f (base f m g j j) (m-1)
  let r := power f (base f m g j (j+1)) (m-1)
  w*((3*j+1)*l+(3*j+2)*r)

def sumNum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumNum f n + f n

def total (g : Coefficients) (m N mask : Nat) : Nat :=
  sumNum (fun j => panel (pick ((mask >>> (2*j))%4)) g m j) N

structure Record where
  coefficients : Coefficients
  degreeIndex : Nat
  panels : Nat
  mask : Nat
  bound : Nat
  deriving Inhabited

def Record.check (r : Record) : Bool := decide (total r.coefficients r.degreeIndex r.panels r.mask ≤ r.bound)

structure Verified where
  record : Record
  checked : record.check = true

instance : Inhabited Verified where
  default := ⟨⟨default,0,0,0,0⟩,by decide⟩

end Borcea.PanelSum
