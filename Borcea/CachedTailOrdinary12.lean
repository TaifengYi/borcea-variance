import Borcea.CachedTailOrdinary12.Part00
import Borcea.CachedTailOrdinary12.Part01

namespace Borcea.LowDegreeCover.CachedTailOrdinary12
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def tree : OrdinaryCache.Index DeferredOrdinary12.table.getRow := (.join 830 treePart00 treePart01)

def table : OrdinaryTable 12 := OrdinaryCache.table DeferredOrdinary12.table tree

theorem table_eq : table = DeferredOrdinary12.table := OrdinaryCache.table_eq ..

end Borcea.LowDegreeCover.CachedTailOrdinary12
