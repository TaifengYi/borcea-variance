import Borcea.EndpointTenthCells

namespace Borcea.TenthCells.UpperMass

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def node5 : Tree := .leaf ⟨(0022/1000),(0489/1000),(0492/1000),(0478/1000),250⟩
private theorem node5Checked : node5.check ⟨(42426/1000),(44304/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node6 : Tree := .leaf ⟨(0022/1000),(0489/1000),(0492/1000),(0478/1000),252⟩
private theorem node6Checked : node6.check ⟨(44304/1000),(46266/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node4 : Tree := .x (44304/1000) node5 node6
private theorem node4Checked : node4.check ⟨(42426/1000),(46266/1000),75/1000,(05375/10000)⟩ = true := by
  change (node5.check ⟨(42426/1000),(44304/1000),75/1000,(05375/10000)⟩ && node6.check ⟨(44304/1000),(46266/1000),75/1000,(05375/10000)⟩) = true
  simp only [node5Checked,node6Checked, Bool.and_self]

private def node8 : Tree := .leaf ⟨(0022/1000),(0489/1000),(0492/1000),(0478/1000),253⟩
private theorem node8Checked : node8.check ⟨(46266/1000),(48315/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node9 : Tree := .leaf ⟨(0023/1000),(0488/1000),(0491/1000),(0477/1000),254⟩
private theorem node9Checked : node9.check ⟨(48315/1000),(50454/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node7 : Tree := .x (48315/1000) node8 node9
private theorem node7Checked : node7.check ⟨(46266/1000),(50454/1000),75/1000,(05375/10000)⟩ = true := by
  change (node8.check ⟨(46266/1000),(48315/1000),75/1000,(05375/10000)⟩ && node9.check ⟨(48315/1000),(50454/1000),75/1000,(05375/10000)⟩) = true
  simp only [node8Checked,node9Checked, Bool.and_self]

private def node3 : Tree := .x (46266/1000) node4 node7
private theorem node3Checked : node3.check ⟨(42426/1000),(50454/1000),75/1000,(05375/10000)⟩ = true := by
  change (node4.check ⟨(42426/1000),(46266/1000),75/1000,(05375/10000)⟩ && node7.check ⟨(46266/1000),(50454/1000),75/1000,(05375/10000)⟩) = true
  simp only [node4Checked,node7Checked, Bool.and_self]

private def node10 : Tree := .leaf ⟨(0023/1000),(0488/1000),(0491/1000),(0477/1000),184⟩
private theorem node10Checked : node10.check ⟨(42426/1000),(50454/1000),(05375/10000),1⟩ = true := by decide +kernel

private def node2 : Tree := .i (05375/10000) node3 node10
private theorem node2Checked : node2.check ⟨(42426/1000),(50454/1000),75/1000,1⟩ = true := by
  change (node3.check ⟨(42426/1000),(50454/1000),75/1000,(05375/10000)⟩ && node10.check ⟨(42426/1000),(50454/1000),(05375/10000),1⟩) = true
  simp only [node3Checked,node10Checked, Bool.and_self]

private def node14 : Tree := .leaf ⟨(0023/1000),(0488/1000),(0491/1000),(0477/1000),254⟩
private theorem node14Checked : node14.check ⟨(50454/1000),(52688/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node15 : Tree := .leaf ⟨(0024/1000),(0488/1000),(0491/1000),(0476/1000),255⟩
private theorem node15Checked : node15.check ⟨(52688/1000),(5502/100),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node13 : Tree := .x (52688/1000) node14 node15
private theorem node13Checked : node13.check ⟨(50454/1000),(5502/100),75/1000,(05375/10000)⟩ = true := by
  change (node14.check ⟨(50454/1000),(52688/1000),75/1000,(05375/10000)⟩ && node15.check ⟨(52688/1000),(5502/100),75/1000,(05375/10000)⟩) = true
  simp only [node14Checked,node15Checked, Bool.and_self]

private def node16 : Tree := .leaf ⟨(0025/1000),(0487/1000),(0491/1000),(0475/1000),255⟩
private theorem node16Checked : node16.check ⟨(5502/100),60,75/1000,(05375/10000)⟩ = true := by decide +kernel

private def node12 : Tree := .x (5502/100) node13 node16
private theorem node12Checked : node12.check ⟨(50454/1000),60,75/1000,(05375/10000)⟩ = true := by
  change (node13.check ⟨(50454/1000),(5502/100),75/1000,(05375/10000)⟩ && node16.check ⟨(5502/100),60,75/1000,(05375/10000)⟩) = true
  simp only [node13Checked,node16Checked, Bool.and_self]

private def node17 : Tree := .leaf ⟨(0025/1000),(0487/1000),(0491/1000),(0475/1000),193⟩
private theorem node17Checked : node17.check ⟨(50454/1000),60,(05375/10000),1⟩ = true := by decide +kernel

private def node11 : Tree := .i (05375/10000) node12 node17
private theorem node11Checked : node11.check ⟨(50454/1000),60,75/1000,1⟩ = true := by
  change (node12.check ⟨(50454/1000),60,75/1000,(05375/10000)⟩ && node17.check ⟨(50454/1000),60,(05375/10000),1⟩) = true
  simp only [node12Checked,node17Checked, Bool.and_self]

private def node1 : Tree := .x (50454/1000) node2 node11
private theorem node1Checked : node1.check ⟨(42426/1000),60,75/1000,1⟩ = true := by
  change (node2.check ⟨(42426/1000),(50454/1000),75/1000,1⟩ && node11.check ⟨(50454/1000),60,75/1000,1⟩) = true
  simp only [node2Checked,node11Checked, Bool.and_self]

def upperTree1 : Tree := node1
theorem upperValid1 : upperTree1.check ⟨(42426/1000),60,75/1000,1⟩ = true := node1Checked

end Borcea.TenthCells.UpperMass
