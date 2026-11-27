import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf232 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨2916/5,4332/5⟩⟩ = true := by decide +kernel

theorem checkLeaf233 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨23/60,3/5⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf234 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨23/60,3/5⟩,⟨300,4332/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
