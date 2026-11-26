import Borcea.DeferredOrdinary11.Part00
import Borcea.DeferredOrdinary11.Part01
import Borcea.DeferredOrdinary11.Part02
import Borcea.DeferredOrdinary11.Part03
import Borcea.DeferredOrdinary11.Part04

namespace Borcea.LowDegreeCover.DeferredOrdinary11
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


def table : OrdinaryTable 11 :=
  ⟨domain,by decide +kernel,by decide +kernel,fun id =>
    (if id<623 then (if id<326 then rowsPart00 id else rowsPart01 id) else (if id<1031 then rowsPart02 id else (if id<1562 then rowsPart03 id else rowsPart04 id)))⟩

end Borcea.LowDegreeCover.DeferredOrdinary11
