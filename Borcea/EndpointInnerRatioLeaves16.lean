import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf113 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,9/40⟩,⟨14351/200,2176/25⟩⟩ = true := by decide +kernel

theorem checkLeaf114 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,61/240⟩,⟨14351/200,2176/25⟩⟩ = true := by decide +kernel

theorem checkLeaf115 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨14351/200,2176/25⟩⟩ = true := by decide +kernel

theorem checkLeaf116 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨14351/200,2176/25⟩⟩ = true := by decide +kernel

theorem checkLeaf117 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨2176/25,11761/100⟩⟩ = true := by decide +kernel

theorem checkLeaf118 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,9/40⟩,⟨2176/25,11761/100⟩⟩ = true := by decide +kernel

theorem checkLeaf119 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,61/240⟩,⟨2176/25,11761/100⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
