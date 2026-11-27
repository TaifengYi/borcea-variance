import Borcea.EndpointArchiveCutTree

namespace Borcea.ArchiveSymbol.FiveThousand.Ratio22To62

open ExteriorArchiveBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def budget (b : Box) : ℚ := 23/(b.kl/(10^10:ℚ))

private def leaf0box : Box := ⟨220000000000,270000000000,0,124000000⟩
private theorem leaf0 : LeafOK (boxWindow leaf0box 13 (budget leaf0box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=30) (by decide +kernel) (by decide +kernel)

private def leaf1box : Box := ⟨270000000000,320000000000,0,124000000⟩
private theorem leaf1 : LeafOK (boxWindow leaf1box 13 (budget leaf1box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=35) (by decide +kernel) (by decide +kernel)

private def leaf2box : Box := ⟨320000000000,420000000000,0,124000000⟩
private theorem leaf2 : LeafOK (boxWindow leaf2box 13 (budget leaf2box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=46) (by decide +kernel) (by decide +kernel)

private def leaf3box : Box := ⟨420000000000,620000000000,0,124000000⟩
private theorem leaf3 : LeafOK (boxWindow leaf3box 10 (budget leaf3box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=67) (by decide +kernel) (by decide +kernel)

def box : Box := ⟨220000000000,620000000000,0,124000000⟩
def tree : CutTree := (.splitK ((.splitK ((.splitK (.leaf 13) (.leaf 13))) (.leaf 13))) (.leaf 10))

theorem checked : TreeOK budget 390 (11/20) (1/1000) tree box := ⟨⟨⟨leaf0,leaf1⟩,leaf2⟩,leaf3⟩

end Borcea.ArchiveSymbol.FiveThousand.Ratio22To62
