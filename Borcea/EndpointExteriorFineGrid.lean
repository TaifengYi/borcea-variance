import Borcea.EndpointSmallMassGrid

namespace Borcea.ExteriorFineGrid

def node (j : ℕ) : ℚ := (j:ℚ)/64
def kLo (i : ℕ) : ℚ := 20+10*i
def wLo (b : ℕ) : ℚ := 20*b
def wHi (i b : ℕ) : ℚ := min (wLo b+20) ((4/3)*(kLo i+10))

def level (i : ℕ) : ℕ := if i<4 then 22 else if i<8 then 17 else 14

def radial (i j : ℕ) : ℚ := kLo i*(6/7)*(node j)^2/(2+(4/3)*node (j+1))
def phase (i b j : ℕ) : ℚ :=
  let h := node (j+1)
  if j<25 then (1-(7/3)*h)*node j*(level i)+(1/2-h/(3*(1-h)))*(node j)^2*wLo b-h/(1-h) else 0
def linear (i b j : ℕ) : ℚ := ((level i:ℚ)-1)*node j-(node (j+1))^2*wHi i b/2
def score (i b j : ℕ) : ℚ := max (radial i j) (max (phase i b j) (linear i b j))
def quant (x : ℚ) := (⌊16*x⌋₊:ℚ)/16
def step (i b j : ℕ) : ℚ := ((2*j+1:ℕ):ℚ)/(2*64^2)*(21/20)*SmallMassGrid.negExp (quant (score i b j))
def good (i b : ℕ) : Bool := decide (wHi i b < wLo b ∨
  wHi i b*(∑ j ∈ Finset.range 96,step i b j) ≤ 9/10)

end Borcea.ExteriorFineGrid