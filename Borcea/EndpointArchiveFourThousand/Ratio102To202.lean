import Borcea.EndpointArchiveCutoffCommon

namespace Borcea.ArchiveSymbol.FourThousand.Ratio102To202
open ExteriorArchiveBoxes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def cell0w := boxWindow ⟨1616000000000,1818000000000,404000000,505000000⟩ 17 (driftBudget (some 15) ⟨1616000000000,1818000000000,404000000,505000000⟩)
private theorem cell0p0 : Passes cell0w (1/1000) 0 16 := passes_of_list (by decide +kernel)
private theorem cell0p16 : Passes cell0w (1/1000) 16 32 := passes_of_list (by decide +kernel)
private theorem cell0p32 : Passes cell0w (1/1000) 32 48 := passes_of_list (by decide +kernel)
private theorem cell0p48 : Passes cell0w (1/1000) 48 64 := passes_of_list (by decide +kernel)
private theorem cell0p64 : Passes cell0w (1/1000) 64 80 := passes_of_list (by decide +kernel)
private theorem cell0p80 : Passes cell0w (1/1000) 80 96 := passes_of_list (by decide +kernel)
private theorem cell0p96 : Passes cell0w (1/1000) 96 112 := passes_of_list (by decide +kernel)
private theorem cell0p112 : Passes cell0w (1/1000) 112 128 := passes_of_list (by decide +kernel)
private theorem cell0p128 : Passes cell0w (1/1000) 128 144 := passes_of_list (by decide +kernel)
private theorem cell0p144 : Passes cell0w (1/1000) 144 160 := passes_of_list (by decide +kernel)
private theorem cell0p160 : Passes cell0w (1/1000) 160 176 := passes_of_list (by decide +kernel)
private theorem cell0p176 : Passes cell0w (1/1000) 176 182 := passes_of_list (by decide +kernel)
private theorem cell0 : LeafOK cell0w 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=182) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join cell0p0 cell0p16) cell0p32) (Passes.join (Passes.join cell0p48 cell0p64) cell0p80)) (Passes.join (Passes.join (Passes.join cell0p96 cell0p112) cell0p128) (Passes.join (Passes.join cell0p144 cell0p160) cell0p176))))

private def cell1w := boxWindow ⟨1818000000000,2020000000000,404000000,505000000⟩ 16 (driftBudget (some 15) ⟨1818000000000,2020000000000,404000000,505000000⟩)
private theorem cell1p0 : Passes cell1w (1/1000) 0 16 := passes_of_list (by decide +kernel)
private theorem cell1p16 : Passes cell1w (1/1000) 16 32 := passes_of_list (by decide +kernel)
private theorem cell1p32 : Passes cell1w (1/1000) 32 48 := passes_of_list (by decide +kernel)
private theorem cell1p48 : Passes cell1w (1/1000) 48 64 := passes_of_list (by decide +kernel)
private theorem cell1p64 : Passes cell1w (1/1000) 64 80 := passes_of_list (by decide +kernel)
private theorem cell1p80 : Passes cell1w (1/1000) 80 96 := passes_of_list (by decide +kernel)
private theorem cell1p96 : Passes cell1w (1/1000) 96 112 := passes_of_list (by decide +kernel)
private theorem cell1p112 : Passes cell1w (1/1000) 112 128 := passes_of_list (by decide +kernel)
private theorem cell1p128 : Passes cell1w (1/1000) 128 144 := passes_of_list (by decide +kernel)
private theorem cell1p144 : Passes cell1w (1/1000) 144 160 := passes_of_list (by decide +kernel)
private theorem cell1p160 : Passes cell1w (1/1000) 160 176 := passes_of_list (by decide +kernel)
private theorem cell1p176 : Passes cell1w (1/1000) 176 192 := passes_of_list (by decide +kernel)
private theorem cell1p192 : Passes cell1w (1/1000) 192 202 := passes_of_list (by decide +kernel)
private theorem cell1 : LeafOK cell1w 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=202) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join cell1p0 cell1p16) (Passes.join cell1p32 cell1p48)) (Passes.join (Passes.join cell1p64 cell1p80) cell1p96)) (Passes.join (Passes.join (Passes.join cell1p112 cell1p128) cell1p144) (Passes.join (Passes.join cell1p160 cell1p176) cell1p192))))

def box : Box := ⟨1616000000000,2020000000000,404000000,505000000⟩
def tree : CutTree := (.splitK (.leaf 17) (.leaf 16))
theorem checked : TreeOK (driftBudget (some 15)) 390 (11/20) (1/1000) tree box := ⟨cell0,cell1⟩

end Borcea.ArchiveSymbol.FourThousand.Ratio102To202
