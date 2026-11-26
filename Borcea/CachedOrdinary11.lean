import Borcea.CachedOrdinary11.Part00
import Borcea.CachedOrdinary11.Part01

namespace Borcea.LowDegreeCover.CachedOrdinary11
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def tree : OrdinaryCache.Index DeferredOrdinary11.table.getRow := (.join 156 treePart00 treePart01)

def table : OrdinaryTable 11 := OrdinaryCache.table DeferredOrdinary11.table tree

theorem table_eq : table = DeferredOrdinary11.table := OrdinaryCache.table_eq ..

end Borcea.LowDegreeCover.CachedOrdinary11
