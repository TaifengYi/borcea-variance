import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace Borcea.SmallMassGrid

def node (j : ℕ) : ℚ := (j:ℚ)/128
def early (t : ℚ) : ℚ := 42/1000*t+40/100*t^2
def late (t : ℚ) : ℚ := 39/100*t*(1-t)
def point (j : ℕ) : ℚ := if j≤64 then early (node j) else late (node j)
def cell (j : ℕ) : ℚ := if j<64 then early (node j) else late (node (j+1))

/-- The Taylor polynomial of degree eight, evaluated by Horner's rule. -/
def taylor (x : ℚ) : ℚ :=
  1+x*(1+x/2*(1+x/3*(1+x/4*(1+x/5*(1+x/6*(1+x/7*(1+x/8)))))))

def negExp (y : ℚ) : ℚ := (⌈1000000/taylor y⌉₊:ℚ)/1000000
def posExp (y : ℚ) : ℚ := ((1-y/256)⁻¹)^256
def probe (b j : ℕ) : ℚ := (b+1:ℚ)*(1-node j)^2/2
def step (b j : ℕ) : ℚ := ((2*j+1:ℕ):ℚ)/(2*128^2)*negExp ((b:ℚ)*cell j)
def bound (b j : ℕ) : ℚ :=
  negExp ((b:ℚ)*point j) + 328/1000000*posExp (probe b j) +
    (b+1:ℚ)/(999/1000)*(∑ k ∈ Finset.range j, step b k)

def stops : Array ℕ := #[64,64,64,64,64,64,64,64,64,64,64,69,70,71,72,73,74,75,75,76,77,78,78,79,80,80,81,82,82,83,83,84,84,85,86,86,86,87,87,88,88,89,89,90,90,90,91,91,91,92,92,92,93,93,93,94,94,94,95,95,95,96,96,96,96,97,97,97,97,98,98,98,98,99,99,99,99,99,100,100,100,100,100,101,101,101,101,101,101,102,102,102,102,102,102,103,103,103,103]
def stop (b : ℕ) : ℕ := stops[b-29]?.getD 0

def good (b : ℕ) : Bool := decide (stop b ≤ 128 ∧ probe b (stop b) < 256 ∧ bound b (stop b) < 1)

end Borcea.SmallMassGrid
