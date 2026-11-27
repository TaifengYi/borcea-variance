import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf134 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨2009/20,12477/100⟩⟩ = true := by decide +kernel

theorem checkLeaf135 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,9/40⟩,⟨12477/100,17341/100⟩⟩ = true := by decide +kernel

theorem checkLeaf136 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,17/60⟩,⟨12477/100,17341/100⟩⟩ = true := by decide +kernel

theorem checkLeaf137 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨12477/100,17341/100⟩⟩ = true := by decide +kernel

theorem checkLeaf138 : Cover.leaf.check (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨7613/100,12477/100⟩⟩ = true := by decide +kernel

theorem checkLeaf139 : Cover.leaf.check (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨12477/100,17341/100⟩⟩ = true := by decide +kernel

theorem checkLeaf140 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,47/240⟩,⟨11097/100,35097/200⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
