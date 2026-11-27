import Borcea.EndpointSmallMassGrid

namespace Borcea.TenthMid
open SmallMassGrid (negExp posExp)

def width (b : ℕ) : ℕ := if b<20 then 5 else if b<40 then 10 else if b<60 then 20 else 40
def lowerNat (b : ℕ) : ℕ := if b<20 then 100+5*b else if b<40 then 200+10*(b-20) else if b<60 then 400+20*(b-40) else 800+40*(b-60)
def lower (b : ℕ) : ℚ := lowerNat b
def upper (b : ℕ) : ℚ := lower b+width b
def fee (b : ℕ) : ℚ := 25*upper b/1000000
def node (j : ℕ) : ℚ := (j:ℚ)/128
def early (t : ℚ) : ℚ := 35/1000*t+385/1000*t^2
def late (t : ℚ) : ℚ := 43/100*t*(1-t)
def point (j : ℕ) : ℚ := if j≤64 then early (node j) else late (node j)
def cell (j : ℕ) : ℚ := if j<64 then early (node j) else late (node (j+1))
def probe (b j : ℕ) : ℚ := upper b*(1-node j)^2/2
def step (b j : ℕ) : ℚ := ((2*j+1:ℕ):ℚ)/(2*128^2)*negExp (lower b*cell j)
def bound (b j : ℕ) : ℚ := negExp (lower b*point j)+fee b*posExp (probe b j)+upper b/(968/1000)*(∑ k ∈ Finset.range j,step b k)
def stops : Array ℕ := #[105,106,107,108,108,109,110,110,111,112,112,113,113,113,114,114,114,115,115,115,116,116,117,117,118,118,118,119,119,119,120,120,120,120,120,121,121,121,121,121,122,122,122,122,123,123,123,123,123,123,124,124,124,124,124,124,124,124,124,124,125,125,125,125,125]
def stop (b : ℕ) : ℕ := stops[b]?.getD 0
def good (b : ℕ) : Bool := decide (stop b≤128 ∧ probe b (stop b)<256 ∧ bound b (stop b)<1)

end Borcea.TenthMid
