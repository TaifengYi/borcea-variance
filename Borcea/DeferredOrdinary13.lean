import Borcea.DeferredOrdinary13.Part00
import Borcea.DeferredOrdinary13.Part01
import Borcea.DeferredOrdinary13.Part02
import Borcea.DeferredOrdinary13.Part03
import Borcea.DeferredOrdinary13.Part04

namespace Borcea.LowDegreeCover.DeferredOrdinary13
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


def table : OrdinaryTable 13 :=
  ⟨domain,by decide +kernel,by decide +kernel,fun id =>
    (if id<722 then (if id<369 then rowsPart00 id else rowsPart01 id) else (if id<1106 then rowsPart02 id else (if id<1632 then rowsPart03 id else rowsPart04 id)))⟩

end Borcea.LowDegreeCover.DeferredOrdinary13
