import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf127 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,23/96⟩,⟨7613/100,2009/20⟩⟩ = true := by decide +kernel

theorem checkLeaf128 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨23/96,61/240⟩,⟨7613/100,2009/20⟩⟩ = true := by decide +kernel

theorem checkLeaf129 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,17/60⟩,⟨7613/100,8829/100⟩⟩ = true := by decide +kernel

theorem checkLeaf130 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,17/60⟩,⟨8829/100,2009/20⟩⟩ = true := by decide +kernel

theorem checkLeaf131 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨7613/100,2009/20⟩⟩ = true := by decide +kernel

theorem checkLeaf132 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,9/40⟩,⟨2009/20,12477/100⟩⟩ = true := by decide +kernel

theorem checkLeaf133 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,17/60⟩,⟨2009/20,12477/100⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
