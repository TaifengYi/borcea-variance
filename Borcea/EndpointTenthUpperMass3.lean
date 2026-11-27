import Borcea.EndpointTenthCells

namespace Borcea.TenthCells.UpperMass

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def node5 : Tree := .leaf ⟨(0042/1000),(0479/1000),(0484/1000),(046/100),256⟩
private theorem node5Checked : node5.check ⟨150,(169565/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node6 : Tree := .leaf ⟨(0044/1000),(0478/1000),(0483/1000),(0458/1000),256⟩
private theorem node6Checked : node6.check ⟨(169565/1000),(191683/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node4 : Tree := .x (169565/1000) node5 node6
private theorem node4Checked : node4.check ⟨150,(191683/1000),75/1000,(05375/10000)⟩ = true := by
  change (node5.check ⟨150,(169565/1000),75/1000,(05375/10000)⟩ && node6.check ⟨(169565/1000),(191683/1000),75/1000,(05375/10000)⟩) = true
  simp only [node5Checked,node6Checked, Bool.and_self]

private def node7 : Tree := .leaf ⟨(005/100),(0476/1000),(0481/1000),(0453/1000),256⟩
private theorem node7Checked : node7.check ⟨(191683/1000),(244949/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node3 : Tree := .x (191683/1000) node4 node7
private theorem node3Checked : node3.check ⟨150,(244949/1000),75/1000,(05375/10000)⟩ = true := by
  change (node4.check ⟨150,(191683/1000),75/1000,(05375/10000)⟩ && node7.check ⟨(191683/1000),(244949/1000),75/1000,(05375/10000)⟩) = true
  simp only [node4Checked,node7Checked, Bool.and_self]

private def node8 : Tree := .leaf ⟨(005/100),(0476/1000),(0481/1000),(0453/1000),228⟩
private theorem node8Checked : node8.check ⟨150,(244949/1000),(05375/10000),1⟩ = true := by decide +kernel

private def node2 : Tree := .i (05375/10000) node3 node8
private theorem node2Checked : node2.check ⟨150,(244949/1000),75/1000,1⟩ = true := by
  change (node3.check ⟨150,(244949/1000),75/1000,(05375/10000)⟩ && node8.check ⟨150,(244949/1000),(05375/10000),1⟩) = true
  simp only [node3Checked,node8Checked, Bool.and_self]

private def node11 : Tree := .leaf ⟨(0056/1000),(0473/1000),(0478/1000),(0448/1000),256⟩
private theorem node11Checked : node11.check ⟨(244949/1000),(313017/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node12 : Tree := .leaf ⟨(0064/1000),(0469/1000),(0475/1000),(0441/1000),256⟩
private theorem node12Checked : node12.check ⟨(313017/1000),400,75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node10 : Tree := .x (313017/1000) node11 node12
private theorem node10Checked : node10.check ⟨(244949/1000),400,75/1000,(05375/10000)⟩ = true := by
  change (node11.check ⟨(244949/1000),(313017/1000),75/1000,(05375/10000)⟩ && node12.check ⟨(313017/1000),400,75/1000,(05375/10000)⟩) = true
  simp only [node11Checked,node12Checked, Bool.and_self]

private def node13 : Tree := .leaf ⟨(0064/1000),(0469/1000),(0475/1000),(0441/1000),237⟩
private theorem node13Checked : node13.check ⟨(244949/1000),400,(05375/10000),1⟩ = true := by decide +kernel

private def node9 : Tree := .i (05375/10000) node10 node13
private theorem node9Checked : node9.check ⟨(244949/1000),400,75/1000,1⟩ = true := by
  change (node10.check ⟨(244949/1000),400,75/1000,(05375/10000)⟩ && node13.check ⟨(244949/1000),400,(05375/10000),1⟩) = true
  simp only [node10Checked,node13Checked, Bool.and_self]

private def node1 : Tree := .x (244949/1000) node2 node9
private theorem node1Checked : node1.check ⟨150,400,75/1000,1⟩ = true := by
  change (node2.check ⟨150,(244949/1000),75/1000,1⟩ && node9.check ⟨(244949/1000),400,75/1000,1⟩) = true
  simp only [node2Checked,node9Checked, Bool.and_self]

def upperTree3 : Tree := node1
theorem upperValid3 : upperTree3.check ⟨150,400,75/1000,1⟩ = true := node1Checked

end Borcea.TenthCells.UpperMass
