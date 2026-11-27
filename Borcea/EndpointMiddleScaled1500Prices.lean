import Borcea.EndpointMiddleScaledAlternative

namespace Borcea.ScaledDrift

def angularWeight (b : Box) : ℚ :=
  1 + 1/(1-2*b.imag) + min (1/b.lo) (9/10+(11/25)/(1-2*b.imag))

def weakTail (b : Box) : ℚ := if b.hi≤5/2 then 1/10000 else 1/100

def DirectInterior (b : Box) : Prop :=
  sumPrice (panelDirect b)+1/100 < (if 29/10≤b.lo then 89/100 else 71/100 : ℚ)

def AdjInterior (l A : ℚ) (b : Box) : Prop :=
  (b.imag≤23/100 ∨ (b.imag≤2/5 ∧ 5*(1+A)≤l*b.root)) ∧ b.imag<1/2 ∧
  angularWeight b*(1/38+sumPrice (panelCubic b)+A*weakTail b) +
    121/200 * min 1 ((68/25)*A/(1+A)) < 85/100

instance (b : Box) : Decidable (DirectInterior b) := by unfold DirectInterior;infer_instance
instance (l A : ℚ) (b : Box) : Decidable (AdjInterior l A b) := by unfold AdjInterior;infer_instance

end Borcea.ScaledDrift
