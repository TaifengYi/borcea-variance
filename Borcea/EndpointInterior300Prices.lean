import Borcea.EndpointMiddleScaled1500Prices

namespace Borcea.ScaledDrift.Interior300
open Borcea.ScaledDrift

def round (r : ℚ) := (⌈10000000*r⌉₊:ℚ)/10000000

def kernelPrice (b : Box) (x h : ℚ) :=
  let u := h/b.root
  let c := 1/2-b.imag-u*(1/3+u/(4*(1-u)))
  let e := b.lo*x+min (c*x^2) (c*h^2)
  let factor := if u<1 then min (9/2) (1/(1-u)) else 9/2
  min (priced factor (x^2/(3*(1+u))))
    (if u<9/10 then priced (1/(1-u)) e else 3)

def angularCell (b : Box) (x h : ℚ) :=
  let c := 1-2*b.imag
  let d := 1/(b.lo+c*x)
  min (1+1/c+min d (9/10+(11/25)/c)) (1+d+d^2+h*d)

def dirPanel (b : Box) (k : ℕ) := round (kernelPrice b (node k) (node (k+1)))

def adjPanel (b : Box) (k : ℕ) := round ((node (k+1))/b.root * kernelPrice b (node k) (node (k+1))
  * angularCell b (node k) (node (k+1)))

def endWeight (b : Box) (j₀ A : ℚ) :=
  if 0<j₀ then min (angularWeight b) (1+1/b.lo^2+1/b.lo+2*(1+A)/j₀) else angularWeight b

def Direct (b : Box) : Prop := 12/1000+578/1000/32+sumPrice (dirPanel b)+1/100<1

def Adjoint (b : Box) (j₀ A Z : ℚ) : Prop :=
  12/1000*endWeight b j₀ A + 638/1000/32 + sumPrice (adjPanel b)
    + A*weakTail b*angularWeight b < Z

instance (b : Box) : Decidable (Direct b) := by unfold Direct;infer_instance
instance (b : Box) (j₀ A Z : ℚ) : Decidable (Adjoint b j₀ A Z) := by unfold Adjoint;infer_instance

end Borcea.ScaledDrift.Interior300
