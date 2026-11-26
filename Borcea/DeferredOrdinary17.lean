import Borcea.DeferredOrdinary17.Part00
import Borcea.DeferredOrdinary17.Part01
import Borcea.DeferredOrdinary17.Part02
import Borcea.DeferredOrdinary17.Part03

namespace Borcea.LowDegreeCover.DeferredOrdinary17
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


def table : OrdinaryTable 17 :=
  ⟨domain,by decide +kernel,by decide +kernel,fun id =>
    (if id<738 then (if id<386 then rowsPart00 id else rowsPart01 id) else (if id<1159 then rowsPart02 id else rowsPart03 id))⟩

end Borcea.LowDegreeCover.DeferredOrdinary17
