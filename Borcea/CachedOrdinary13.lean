import Borcea.CachedOrdinary13.Part00
import Borcea.CachedOrdinary13.Part01
import Borcea.CachedOrdinary13.Part02

namespace Borcea.LowDegreeCover.CachedOrdinary13
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def tree : OrdinaryCache.Index DeferredOrdinary13.table.getRow := (.join 987 treePart00 (.join 1398 treePart01 treePart02))

def table : OrdinaryTable 13 := OrdinaryCache.table DeferredOrdinary13.table tree

theorem table_eq : table = DeferredOrdinary13.table := OrdinaryCache.table_eq ..

end Borcea.LowDegreeCover.CachedOrdinary13
