import Borcea.EndpointTenthCells

namespace Borcea.TenthCells.UpperMass

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def node6 : Tree := .leaf ⟨(0026/1000),(0487/1000),(049/100),(0474/1000),256⟩
private theorem node6Checked : node6.check ⟨60,(63536/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node7 : Tree := .leaf ⟨(0026/1000),(0487/1000),(049/100),(0474/1000),256⟩
private theorem node7Checked : node7.check ⟨(63536/1000),(67281/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node5 : Tree := .x (63536/1000) node6 node7
private theorem node5Checked : node5.check ⟨60,(67281/1000),75/1000,(05375/10000)⟩ = true := by
  change (node6.check ⟨60,(63536/1000),75/1000,(05375/10000)⟩ && node7.check ⟨(63536/1000),(67281/1000),75/1000,(05375/10000)⟩) = true
  simp only [node6Checked,node7Checked, Bool.and_self]

private def node8 : Tree := .leaf ⟨(0028/1000),(0486/1000),(049/100),(0473/1000),256⟩
private theorem node8Checked : node8.check ⟨(67281/1000),(75446/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node4 : Tree := .x (67281/1000) node5 node8
private theorem node4Checked : node4.check ⟨60,(75446/1000),75/1000,(05375/10000)⟩ = true := by
  change (node5.check ⟨60,(67281/1000),75/1000,(05375/10000)⟩ && node8.check ⟨(67281/1000),(75446/1000),75/1000,(05375/10000)⟩) = true
  simp only [node5Checked,node8Checked, Bool.and_self]

private def node9 : Tree := .leaf ⟨(0028/1000),(0486/1000),(049/100),(0473/1000),201⟩
private theorem node9Checked : node9.check ⟨60,(75446/1000),(05375/10000),1⟩ = true := by decide +kernel

private def node3 : Tree := .i (05375/10000) node4 node9
private theorem node3Checked : node3.check ⟨60,(75446/1000),75/1000,1⟩ = true := by
  change (node4.check ⟨60,(75446/1000),75/1000,(05375/10000)⟩ && node9.check ⟨60,(75446/1000),(05375/10000),1⟩) = true
  simp only [node4Checked,node9Checked, Bool.and_self]

private def node12 : Tree := .leaf ⟨(003/100),(0485/1000),(0489/1000),(0471/1000),256⟩
private theorem node12Checked : node12.check ⟨(75446/1000),(84601/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node13 : Tree := .leaf ⟨(0031/1000),(0484/1000),(0488/1000),(047/100),256⟩
private theorem node13Checked : node13.check ⟨(84601/1000),(94868/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node11 : Tree := .x (84601/1000) node12 node13
private theorem node11Checked : node11.check ⟨(75446/1000),(94868/1000),75/1000,(05375/10000)⟩ = true := by
  change (node12.check ⟨(75446/1000),(84601/1000),75/1000,(05375/10000)⟩ && node13.check ⟨(84601/1000),(94868/1000),75/1000,(05375/10000)⟩) = true
  simp only [node12Checked,node13Checked, Bool.and_self]

private def node14 : Tree := .leaf ⟨(0031/1000),(0484/1000),(0488/1000),(047/100),208⟩
private theorem node14Checked : node14.check ⟨(75446/1000),(94868/1000),(05375/10000),1⟩ = true := by decide +kernel

private def node10 : Tree := .i (05375/10000) node11 node14
private theorem node10Checked : node10.check ⟨(75446/1000),(94868/1000),75/1000,1⟩ = true := by
  change (node11.check ⟨(75446/1000),(94868/1000),75/1000,(05375/10000)⟩ && node14.check ⟨(75446/1000),(94868/1000),(05375/10000),1⟩) = true
  simp only [node11Checked,node14Checked, Bool.and_self]

private def node2 : Tree := .x (75446/1000) node3 node10
private theorem node2Checked : node2.check ⟨60,(94868/1000),75/1000,1⟩ = true := by
  change (node3.check ⟨60,(75446/1000),75/1000,1⟩ && node10.check ⟨(75446/1000),(94868/1000),75/1000,1⟩) = true
  simp only [node3Checked,node10Checked, Bool.and_self]

private def node18 : Tree := .leaf ⟨(0033/1000),(0484/1000),(0488/1000),(0468/1000),256⟩
private theorem node18Checked : node18.check ⟨(94868/1000),(10638/100),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node19 : Tree := .leaf ⟨(0035/1000),(0483/1000),(0487/1000),(0466/1000),256⟩
private theorem node19Checked : node19.check ⟨(10638/100),(11929/100),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node17 : Tree := .x (10638/100) node18 node19
private theorem node17Checked : node17.check ⟨(94868/1000),(11929/100),75/1000,(05375/10000)⟩ = true := by
  change (node18.check ⟨(94868/1000),(10638/100),75/1000,(05375/10000)⟩ && node19.check ⟨(10638/100),(11929/100),75/1000,(05375/10000)⟩) = true
  simp only [node18Checked,node19Checked, Bool.and_self]

private def node20 : Tree := .leaf ⟨(0035/1000),(0483/1000),(0487/1000),(0466/1000),214⟩
private theorem node20Checked : node20.check ⟨(94868/1000),(11929/100),(05375/10000),1⟩ = true := by decide +kernel

private def node16 : Tree := .i (05375/10000) node17 node20
private theorem node16Checked : node16.check ⟨(94868/1000),(11929/100),75/1000,1⟩ = true := by
  change (node17.check ⟨(94868/1000),(11929/100),75/1000,(05375/10000)⟩ && node20.check ⟨(94868/1000),(11929/100),(05375/10000),1⟩) = true
  simp only [node17Checked,node20Checked, Bool.and_self]

private def node23 : Tree := .leaf ⟨(0037/1000),(0482/1000),(0486/1000),(0464/1000),256⟩
private theorem node23Checked : node23.check ⟨(11929/100),(133767/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node24 : Tree := .leaf ⟨(0039/1000),(0481/1000),(0485/1000),(0463/1000),256⟩
private theorem node24Checked : node24.check ⟨(133767/1000),150,75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node22 : Tree := .x (133767/1000) node23 node24
private theorem node22Checked : node22.check ⟨(11929/100),150,75/1000,(05375/10000)⟩ = true := by
  change (node23.check ⟨(11929/100),(133767/1000),75/1000,(05375/10000)⟩ && node24.check ⟨(133767/1000),150,75/1000,(05375/10000)⟩) = true
  simp only [node23Checked,node24Checked, Bool.and_self]

private def node25 : Tree := .leaf ⟨(0039/1000),(0481/1000),(0485/1000),(0463/1000),219⟩
private theorem node25Checked : node25.check ⟨(11929/100),150,(05375/10000),1⟩ = true := by decide +kernel

private def node21 : Tree := .i (05375/10000) node22 node25
private theorem node21Checked : node21.check ⟨(11929/100),150,75/1000,1⟩ = true := by
  change (node22.check ⟨(11929/100),150,75/1000,(05375/10000)⟩ && node25.check ⟨(11929/100),150,(05375/10000),1⟩) = true
  simp only [node22Checked,node25Checked, Bool.and_self]

private def node15 : Tree := .x (11929/100) node16 node21
private theorem node15Checked : node15.check ⟨(94868/1000),150,75/1000,1⟩ = true := by
  change (node16.check ⟨(94868/1000),(11929/100),75/1000,1⟩ && node21.check ⟨(11929/100),150,75/1000,1⟩) = true
  simp only [node16Checked,node21Checked, Bool.and_self]

private def node1 : Tree := .x (94868/1000) node2 node15
private theorem node1Checked : node1.check ⟨60,150,75/1000,1⟩ = true := by
  change (node2.check ⟨60,(94868/1000),75/1000,1⟩ && node15.check ⟨(94868/1000),150,75/1000,1⟩) = true
  simp only [node2Checked,node15Checked, Bool.and_self]

def upperTree2 : Tree := node1
theorem upperValid2 : upperTree2.check ⟨60,150,75/1000,1⟩ = true := node1Checked

end Borcea.TenthCells.UpperMass
