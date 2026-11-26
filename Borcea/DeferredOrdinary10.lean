import Borcea.DeferredOrdinary10.Part00
import Borcea.DeferredOrdinary10.Part01
import Borcea.DeferredOrdinary10.Part02
import Borcea.DeferredOrdinary10.Part03
import Borcea.DeferredOrdinary10.Part04
import Borcea.DeferredOrdinary10.Part05
import Borcea.DeferredOrdinary10.Part06
import Borcea.DeferredOrdinary10.Part07
import Borcea.DeferredOrdinary10.Part08
import Borcea.DeferredOrdinary10.Part09
import Borcea.DeferredOrdinary10.Part10

namespace Borcea.LowDegreeCover.DeferredOrdinary10
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


def table : OrdinaryTable 10 :=
  ⟨domain,by decide +kernel,by decide +kernel,fun id =>
    (if id<502 then (if id<188 then (if id<96 then rowsPart00 id else rowsPart01 id) else (if id<301 then rowsPart02 id else (if id<420 then rowsPart03 id else rowsPart04 id))) else (if id<893 then (if id<613 then rowsPart05 id else (if id<735 then rowsPart06 id else rowsPart07 id)) else (if id<1072 then rowsPart08 id else (if id<1243 then rowsPart09 id else rowsPart10 id))))⟩

end Borcea.LowDegreeCover.DeferredOrdinary10
