import Borcea.DeferredOrdinary9.Part00
import Borcea.DeferredOrdinary9.Part01
import Borcea.DeferredOrdinary9.Part02
import Borcea.DeferredOrdinary9.Part03
import Borcea.DeferredOrdinary9.Part04
import Borcea.DeferredOrdinary9.Part05
import Borcea.DeferredOrdinary9.Part06
import Borcea.DeferredOrdinary9.Part07
import Borcea.DeferredOrdinary9.Part08
import Borcea.DeferredOrdinary9.Part09

namespace Borcea.LowDegreeCover.DeferredOrdinary9
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


def table : OrdinaryTable 9 :=
  ⟨domain,by decide +kernel,by decide +kernel,fun id =>
    (if id<570 then (if id<193 then (if id<90 then rowsPart00 id else rowsPart01 id) else (if id<294 then rowsPart02 id else (if id<411 then rowsPart03 id else rowsPart04 id))) else (if id<857 then (if id<703 then rowsPart05 id else rowsPart06 id) else (if id<994 then rowsPart07 id else (if id<1121 then rowsPart08 id else rowsPart09 id))))⟩

end Borcea.LowDegreeCover.DeferredOrdinary9
