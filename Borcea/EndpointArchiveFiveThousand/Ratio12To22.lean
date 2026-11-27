import Borcea.EndpointArchiveCutTree

namespace Borcea.ArchiveSymbol.FiveThousand.Ratio12To22

open ExteriorArchiveBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def budget (b : Box) : ℚ := 2

private def leaf0box : Box := ⟨120000000000,220000000000,0,44000000⟩
private theorem leaf0 : LeafOK (boxWindow leaf0box 5 (budget leaf0box)) 390 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=25) (by decide +kernel) (by decide +kernel)

def box : Box := ⟨120000000000,220000000000,0,44000000⟩
def tree : CutTree := .leaf 5

theorem checked : TreeOK budget 390 (2/5) (1/1000) tree box := leaf0

end Borcea.ArchiveSymbol.FiveThousand.Ratio12To22
