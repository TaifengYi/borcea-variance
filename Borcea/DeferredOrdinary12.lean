import Borcea.DeferredOrdinary12.Part00
import Borcea.DeferredOrdinary12.Part01
import Borcea.DeferredOrdinary12.Part02
import Borcea.DeferredOrdinary12.Part03
import Borcea.DeferredOrdinary12.Part04

namespace Borcea.LowDegreeCover.DeferredOrdinary12
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


def table : OrdinaryTable 12 :=
  ⟨domain,by decide +kernel,by decide +kernel,fun id =>
    (if id<649 then (if id<300 then rowsPart00 id else rowsPart01 id) else (if id<1029 then rowsPart02 id else (if id<1522 then rowsPart03 id else rowsPart04 id)))⟩

end Borcea.LowDegreeCover.DeferredOrdinary12
