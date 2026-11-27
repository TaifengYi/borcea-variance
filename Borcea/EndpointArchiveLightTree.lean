import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay

structure Box where
  kl : Nat
  ku : Nat
  yl : Nat
  yu : Nat

def Box.leftK (b : Box) : Box := {b with ku := (b.kl+b.ku)/2}
def Box.rightK (b : Box) : Box := {b with kl := (b.kl+b.ku)/2}
def Box.leftY (b : Box) : Box := {b with yu := (b.yl+b.yu)/2}
def Box.rightY (b : Box) : Box := {b with yl := (b.yl+b.yu)/2}

def shape (b : Box) (t m stop : Nat) (tauMax : Rat) : Bool :=
  let w := window b.kl b.ku b.yl b.yu t m
  let c := cap w
  decide (0<w.kl ∧ w.kl≤w.ku ∧ 0≤w.yl ∧ w.yl≤w.yu ∧ w.yu<w.tau ∧ w.tau≤1 ∧ w.yu<1 ∧ 0≤w.drift) &&
    decide (w.tau*(1-w.yu)>w.yu ∧ w.tau≤11/20 ∧ w.ku*c<391 ∧ 6*c*w.yu≤1) &&
    decide (0<w.ku ∧ w.ku*c<stop ∧ stop≤390+1 ∧ w.tau≤tauMax)

inductive Tree
  | leaf (t : Nat)
  | splitK (l r : Tree)
  | splitY (l r : Tree)

def Certified (m : Nat) (tauMax ε : Rat) (enhanced : Bool) : Tree → Box → Prop
  | .leaf t, b => ∃ stop, shape b t m stop tauMax=true ∧
      Range (window b.kl b.ku b.yl b.yu t m) ε enhanced 0 stop
  | .splitK l r,b => Certified m tauMax ε enhanced l b.leftK ∧ Certified m tauMax ε enhanced r b.rightK
  | .splitY l r,b => Certified m tauMax ε enhanced l b.leftY ∧ Certified m tauMax ε enhanced r b.rightY

end Borcea.ExteriorReplay
