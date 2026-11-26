import Borcea.CachedMiddleOrdinary12.Part00
import Borcea.CachedMiddleOrdinary12.Part01

namespace Borcea.LowDegreeCover.CachedMiddleOrdinary12
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def tree : OrdinaryCache.Index CachedTailOrdinary12.table.getRow := (.join 525 treePart00 treePart01)

def table : OrdinaryTable 12 := OrdinaryCache.table CachedTailOrdinary12.table tree

theorem table_eq : table = DeferredOrdinary12.table := (OrdinaryCache.table_eq CachedTailOrdinary12.table tree).trans CachedTailOrdinary12.table_eq

end Borcea.LowDegreeCover.CachedMiddleOrdinary12
