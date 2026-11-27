import Borcea.EndpointArchiveCutTree

namespace Borcea.ArchiveSymbol.FiveThousand.Ratio62To102

open ExteriorArchiveBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def budget (b : Box) : ℚ := 18/(b.kl/(10^10:ℚ))

private def leaf0box : Box := ⟨620000000000,720000000000,0,204000000⟩
private theorem leaf0 : LeafOK (boxWindow leaf0box 12 (budget leaf0box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=77) (by decide +kernel) (by decide +kernel)

private def leaf1box : Box := ⟨720000000000,820000000000,0,204000000⟩
private theorem leaf1 : LeafOK (boxWindow leaf1box 10 (budget leaf1box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=88) (by decide +kernel) (by decide +kernel)

private def leaf2box : Box := ⟨820000000000,1020000000000,0,204000000⟩
private theorem leaf2 : LeafOK (boxWindow leaf2box 10 (budget leaf2box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=108) (by decide +kernel) (by decide +kernel)

def box : Box := ⟨620000000000,1020000000000,0,204000000⟩
def tree : CutTree := (.splitK ((.splitK (.leaf 12) (.leaf 10))) (.leaf 10))

theorem checked : TreeOK budget 390 (11/20) (1/1000) tree box := ⟨⟨leaf0,leaf1⟩,leaf2⟩

end Borcea.ArchiveSymbol.FiveThousand.Ratio62To102
