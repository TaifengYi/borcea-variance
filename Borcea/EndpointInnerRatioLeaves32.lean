import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf225 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf226 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨300,2916/5⟩⟩ = true := by decide +kernel

theorem checkLeaf227 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨2916/5,4332/5⟩⟩ = true := by decide +kernel

theorem checkLeaf228 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨29/96,79/240⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf229 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨29/96,79/240⟩,⟨300,4332/5⟩⟩ = true := by decide +kernel

theorem checkLeaf230 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf231 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨300,2916/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
