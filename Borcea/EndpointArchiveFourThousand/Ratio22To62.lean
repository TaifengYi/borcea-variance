import Borcea.EndpointArchiveCutoffCommon

namespace Borcea.ArchiveSymbol.FourThousand.Ratio22To62
open ExteriorArchiveBoxes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def cell0w := boxWindow ⟨496000000000,620000000000,124000000,155000000⟩ 10 (driftBudget (some 23) ⟨496000000000,620000000000,124000000,155000000⟩)
private theorem cell0p0 : Passes cell0w (1/1000) 0 16 := passes_of_list (by decide +kernel)
private theorem cell0p16 : Passes cell0w (1/1000) 16 32 := passes_of_list (by decide +kernel)
private theorem cell0p32 : Passes cell0w (1/1000) 32 48 := passes_of_list (by decide +kernel)
private theorem cell0p48 : Passes cell0w (1/1000) 48 64 := passes_of_list (by decide +kernel)
private theorem cell0p64 : Passes cell0w (1/1000) 64 67 := passes_of_list (by decide +kernel)
private theorem cell0 : LeafOK cell0w 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=67) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join cell0p0 cell0p16) cell0p32) (Passes.join cell0p48 cell0p64)))

def box : Box := ⟨496000000000,620000000000,124000000,155000000⟩
def tree : CutTree := .leaf 10
theorem checked : TreeOK (driftBudget (some 23)) 390 (11/20) (1/1000) tree box := cell0

end Borcea.ArchiveSymbol.FourThousand.Ratio22To62
