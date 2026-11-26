import Borcea.OrdinaryTablePhysical

namespace Borcea.LowDegreeCover.DeferredOrdinaryRows
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

/-- A dynamically checked source row yields exactly the same evidence type
    used by the prechecked ordinary table. -/
def rays (p : TraceProfile) (domain : Interval) (pos neg : OrdinaryRays.Certificate) :
    Option (OrdinaryRow domain) :=
  if h : p.ell=0 ∧ 0≤p.L ∧ 0<p.den ∧ p.num≤2*p.den ∧
      pos.accepts p.toProfile true domain ∧ neg.accepts p.toProfile false domain then
    some ⟨p,.rays pos neg h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
  else none

def angular (p : TraceProfile) (domain : Interval) (cover : RadialCover) :
    Option (OrdinaryRow domain) :=
  if h : cover.accepts p domain then some ⟨p,.angular cover h⟩ else none

end Borcea.LowDegreeCover.DeferredOrdinaryRows
