import Borcea.EndpointArchiveCutoffCommon

namespace Borcea.ArchiveSymbol.FourThousand.Ratio62To102
open ExteriorArchiveBoxes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def cell0w := boxWindow ⟨816000000000,1020000000000,204000000,255000000⟩ 11 (driftBudget (some 18) ⟨816000000000,1020000000000,204000000,255000000⟩)
private theorem cell0p0 : Passes cell0w (1/1000) 0 16 := passes_of_list (by decide +kernel)
private theorem cell0p16 : Passes cell0w (1/1000) 16 32 := passes_of_list (by decide +kernel)
private theorem cell0p32 : Passes cell0w (1/1000) 32 48 := passes_of_list (by decide +kernel)
private theorem cell0p48 : Passes cell0w (1/1000) 48 64 := passes_of_list (by decide +kernel)
private theorem cell0p64 : Passes cell0w (1/1000) 64 80 := passes_of_list (by decide +kernel)
private theorem cell0p80 : Passes cell0w (1/1000) 80 96 := passes_of_list (by decide +kernel)
private theorem cell0p96 : Passes cell0w (1/1000) 96 107 := passes_of_list (by decide +kernel)
private theorem cell0 : LeafOK cell0w 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=107) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join cell0p0 cell0p16) (Passes.join cell0p32 cell0p48)) (Passes.join (Passes.join cell0p64 cell0p80) cell0p96)))

def box : Box := ⟨816000000000,1020000000000,204000000,255000000⟩
def tree : CutTree := .leaf 11
theorem checked : TreeOK (driftBudget (some 18)) 390 (11/20) (1/1000) tree box := cell0

end Borcea.ArchiveSymbol.FourThousand.Ratio62To102
