import Borcea.EndpointTenthCells

namespace Borcea.TenthCells.UpperMass

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def node4 : Tree := .leaf ⟨(0071/1000),(0466/1000),(0472/1000),(0435/1000),256⟩
private theorem node4Checked : node4.check ⟨400,(502974/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node5 : Tree := .leaf ⟨(008/100),(0462/1000),(0467/1000),(0428/1000),256⟩
private theorem node5Checked : node5.check ⟨(502974/1000),(632456/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node3 : Tree := .x (502974/1000) node4 node5
private theorem node3Checked : node3.check ⟨400,(632456/1000),75/1000,(05375/10000)⟩ = true := by
  change (node4.check ⟨400,(502974/1000),75/1000,(05375/10000)⟩ && node5.check ⟨(502974/1000),(632456/1000),75/1000,(05375/10000)⟩) = true
  simp only [node4Checked,node5Checked, Bool.and_self]

private def node6 : Tree := .leaf ⟨(008/100),(0462/1000),(0467/1000),(0428/1000),243⟩
private theorem node6Checked : node6.check ⟨400,(632456/1000),(05375/10000),1⟩ = true := by decide +kernel

private def node2 : Tree := .i (05375/10000) node3 node6
private theorem node2Checked : node2.check ⟨400,(632456/1000),75/1000,1⟩ = true := by
  change (node3.check ⟨400,(632456/1000),75/1000,(05375/10000)⟩ && node6.check ⟨400,(632456/1000),(05375/10000),1⟩) = true
  simp only [node3Checked,node6Checked, Bool.and_self]

private def node9 : Tree := .leaf ⟨(009/100),(0458/1000),(0462/1000),(042/100),256⟩
private theorem node9Checked : node9.check ⟨(632456/1000),(795271/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node10 : Tree := .leaf ⟨(01/10),(0454/1000),(0457/1000),(0413/1000),256⟩
private theorem node10Checked : node10.check ⟨(795271/1000),1000,75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node8 : Tree := .x (795271/1000) node9 node10
private theorem node8Checked : node8.check ⟨(632456/1000),1000,75/1000,(05375/10000)⟩ = true := by
  change (node9.check ⟨(632456/1000),(795271/1000),75/1000,(05375/10000)⟩ && node10.check ⟨(795271/1000),1000,75/1000,(05375/10000)⟩) = true
  simp only [node9Checked,node10Checked, Bool.and_self]

private def node11 : Tree := .leaf ⟨(01/10),(0454/1000),(0457/1000),(0413/1000),247⟩
private theorem node11Checked : node11.check ⟨(632456/1000),1000,(05375/10000),1⟩ = true := by decide +kernel

private def node7 : Tree := .i (05375/10000) node8 node11
private theorem node7Checked : node7.check ⟨(632456/1000),1000,75/1000,1⟩ = true := by
  change (node8.check ⟨(632456/1000),1000,75/1000,(05375/10000)⟩ && node11.check ⟨(632456/1000),1000,(05375/10000),1⟩) = true
  simp only [node8Checked,node11Checked, Bool.and_self]

private def node1 : Tree := .x (632456/1000) node2 node7
private theorem node1Checked : node1.check ⟨400,1000,75/1000,1⟩ = true := by
  change (node2.check ⟨400,(632456/1000),75/1000,1⟩ && node7.check ⟨(632456/1000),1000,75/1000,1⟩) = true
  simp only [node2Checked,node7Checked, Bool.and_self]

def upperTree4 : Tree := node1
theorem upperValid4 : upperTree4.check ⟨400,1000,75/1000,1⟩ = true := node1Checked

end Borcea.TenthCells.UpperMass
