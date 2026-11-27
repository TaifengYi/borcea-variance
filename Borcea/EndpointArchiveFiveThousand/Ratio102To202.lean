import Borcea.EndpointArchiveCutTree

namespace Borcea.ArchiveSymbol.FiveThousand.Ratio102To202

open ExteriorArchiveBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def budget (b : Box) : ℚ := 15/(b.kl/(10^10:ℚ))

private def leaf0box : Box := ⟨1020000000000,1082500000000,0,404000000⟩
private theorem leaf0 : LeafOK (boxWindow leaf0box 17 (budget leaf0box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=114) (by decide +kernel) (by decide +kernel)

private def leaf1box : Box := ⟨1082500000000,1145000000000,0,404000000⟩
private theorem leaf1 : LeafOK (boxWindow leaf1box 18 (budget leaf1box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=120) (by decide +kernel) (by decide +kernel)

private def leaf2box : Box := ⟨1145000000000,1207500000000,0,404000000⟩
private theorem leaf2 : LeafOK (boxWindow leaf2box 16 (budget leaf2box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=127) (by decide +kernel) (by decide +kernel)

private def leaf3box : Box := ⟨1207500000000,1270000000000,0,404000000⟩
private theorem leaf3 : LeafOK (boxWindow leaf3box 17 (budget leaf3box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=132) (by decide +kernel) (by decide +kernel)

private def leaf4box : Box := ⟨1270000000000,1332500000000,0,404000000⟩
private theorem leaf4 : LeafOK (boxWindow leaf4box 17 (budget leaf4box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=139) (by decide +kernel) (by decide +kernel)

private def leaf5box : Box := ⟨1332500000000,1395000000000,0,404000000⟩
private theorem leaf5 : LeafOK (boxWindow leaf5box 18 (budget leaf5box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=145) (by decide +kernel) (by decide +kernel)

private def leaf6box : Box := ⟨1395000000000,1457500000000,0,404000000⟩
private theorem leaf6 : LeafOK (boxWindow leaf6box 16 (budget leaf6box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=152) (by decide +kernel) (by decide +kernel)

private def leaf7box : Box := ⟨1457500000000,1520000000000,0,404000000⟩
private theorem leaf7 : LeafOK (boxWindow leaf7box 16 (budget leaf7box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=158) (by decide +kernel) (by decide +kernel)

private def leaf8box : Box := ⟨1520000000000,2020000000000,0,202000000⟩
private theorem leaf8p0 : Passes (boxWindow leaf8box 8 (budget leaf8box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p32 : Passes (boxWindow leaf8box 8 (budget leaf8box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p64 : Passes (boxWindow leaf8box 8 (budget leaf8box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p96 : Passes (boxWindow leaf8box 8 (budget leaf8box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p128 : Passes (boxWindow leaf8box 8 (budget leaf8box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p160 : Passes (boxWindow leaf8box 8 (budget leaf8box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p192 : Passes (boxWindow leaf8box 8 (budget leaf8box)) (1/1000) 192 209 :=
  passes_of_list (by decide +kernel)
private theorem leaf8 : LeafOK (boxWindow leaf8box 8 (budget leaf8box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=209) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf8p0 leaf8p32) (Passes.join leaf8p64 leaf8p96)) (Passes.join (Passes.join leaf8p128 leaf8p160) leaf8p192)))

private def leaf9box : Box := ⟨1520000000000,1645000000000,202000000,404000000⟩
private theorem leaf9 : LeafOK (boxWindow leaf9box 15 (budget leaf9box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=168) (by decide +kernel) (by decide +kernel)

private def leaf10box : Box := ⟨1645000000000,1770000000000,202000000,404000000⟩
private theorem leaf10 : LeafOK (boxWindow leaf10box 14 (budget leaf10box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=180) (by decide +kernel) (by decide +kernel)

private def leaf11box : Box := ⟨1770000000000,2020000000000,202000000,404000000⟩
private theorem leaf11p0 : Passes (boxWindow leaf11box 14 (budget leaf11box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p32 : Passes (boxWindow leaf11box 14 (budget leaf11box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p64 : Passes (boxWindow leaf11box 14 (budget leaf11box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p96 : Passes (boxWindow leaf11box 14 (budget leaf11box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p128 : Passes (boxWindow leaf11box 14 (budget leaf11box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p160 : Passes (boxWindow leaf11box 14 (budget leaf11box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p192 : Passes (boxWindow leaf11box 14 (budget leaf11box)) (1/1000) 192 205 :=
  passes_of_list (by decide +kernel)
private theorem leaf11 : LeafOK (boxWindow leaf11box 14 (budget leaf11box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=205) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf11p0 leaf11p32) (Passes.join leaf11p64 leaf11p96)) (Passes.join (Passes.join leaf11p128 leaf11p160) leaf11p192)))

def box : Box := ⟨1020000000000,2020000000000,0,404000000⟩
def tree : CutTree := (.splitK ((.splitK ((.splitK ((.splitK (.leaf 17) (.leaf 18))) ((.splitK (.leaf 16) (.leaf 17))))) ((.splitK ((.splitK (.leaf 17) (.leaf 18))) ((.splitK (.leaf 16) (.leaf 16))))))) ((.splitY (.leaf 8) ((.splitK ((.splitK (.leaf 15) (.leaf 14))) (.leaf 14))))))

theorem checked : TreeOK budget 390 (11/20) (1/1000) tree box := ⟨⟨⟨⟨leaf0,leaf1⟩,⟨leaf2,leaf3⟩⟩,⟨⟨leaf4,leaf5⟩,⟨leaf6,leaf7⟩⟩⟩,⟨leaf8,⟨⟨leaf9,leaf10⟩,leaf11⟩⟩⟩

end Borcea.ArchiveSymbol.FiveThousand.Ratio102To202
