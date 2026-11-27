import Borcea.EndpointArchiveCutoffCommon

namespace Borcea.ArchiveSymbol.FourThousand.Ratio12To22
open ExteriorArchiveBoxes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def cell0w := boxWindow ⟨176000000000,220000000000,44000000,55000000⟩ 5 (driftBudget none ⟨176000000000,220000000000,44000000,55000000⟩)
private theorem cell0p0 : Passes cell0w (1/1000) 0 16 := passes_of_list (by decide +kernel)
private theorem cell0p16 : Passes cell0w (1/1000) 16 25 := passes_of_list (by decide +kernel)
private theorem cell0 : LeafOK cell0w 390 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=25) (by decide +kernel) (Passes.prefix (Passes.join cell0p0 cell0p16))

def box : Box := ⟨176000000000,220000000000,44000000,55000000⟩
def tree : CutTree := .leaf 5
theorem checked : TreeOK (driftBudget none) 390 (2/5) (1/1000) tree box := cell0

end Borcea.ArchiveSymbol.FourThousand.Ratio12To22
