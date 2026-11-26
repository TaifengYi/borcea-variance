import Borcea.DeferredOrdinaryRows
import Borcea.SmallFastOrdinary

namespace Borcea.LowDegreeCover.DeferredFastOrdinaryRows
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

def rays (p : TraceProfile) (domain : Interval) (pos neg : OrdinaryRays.Certificate) :
    Option (OrdinaryRow domain) :=
  if h : p.ell=0 ∧ 0≤p.L ∧ 0<p.den ∧ p.num≤2*p.den ∧
      pos.fastAccepts p.toProfile true domain ∧ neg.fastAccepts p.toProfile false domain then
    some ⟨p,.rays pos neg h.1 h.2.1 h.2.2.1 h.2.2.2.1
      (OrdinaryRays.Certificate.of_fast h.2.2.2.2.1)
      (OrdinaryRays.Certificate.of_fast h.2.2.2.2.2)⟩
  else none

def angular (p : TraceProfile) (domain : Interval) (cover : RadialCover) :
    Option (OrdinaryRow domain) :=
  if h : cover.fastAccepts p domain then some ⟨p,.angular cover (RadialCover.of_fast h)⟩ else none

end Borcea.LowDegreeCover.DeferredFastOrdinaryRows
