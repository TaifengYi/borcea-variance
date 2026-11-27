import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf120 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨2176/25,11761/100⟩⟩ = true := by decide +kernel

theorem checkLeaf121 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨2176/25,11761/100⟩⟩ = true := by decide +kernel

theorem checkLeaf122 : Cover.leaf.check (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨5647/100,2176/25⟩⟩ = true := by decide +kernel

theorem checkLeaf123 : Cover.leaf.check (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨2176/25,11761/100⟩⟩ = true := by decide +kernel

theorem checkLeaf124 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,47/240⟩,⟨7613/100,2009/20⟩⟩ = true := by decide +kernel

theorem checkLeaf125 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨47/240,101/480⟩,⟨7613/100,2009/20⟩⟩ = true := by decide +kernel

theorem checkLeaf126 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨101/480,9/40⟩,⟨7613/100,2009/20⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
