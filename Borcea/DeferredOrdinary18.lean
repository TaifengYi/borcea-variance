import Borcea.DeferredOrdinary18.Part00
import Borcea.DeferredOrdinary18.Part01
import Borcea.DeferredOrdinary18.Part02
import Borcea.DeferredOrdinary18.Part03

namespace Borcea.LowDegreeCover.DeferredOrdinary18
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


def table : OrdinaryTable 18 :=
  ⟨domain,by decide +kernel,by decide +kernel,fun id =>
    (if id<707 then (if id<369 then rowsPart00 id else rowsPart01 id) else (if id<1107 then rowsPart02 id else rowsPart03 id))⟩

end Borcea.LowDegreeCover.DeferredOrdinary18
