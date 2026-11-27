import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf204 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨79/240,23/60⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf205 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨79/240,23/60⟩,⟨300,3888/5⟩⟩ = true := by decide +kernel

theorem checkLeaf206 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨23/60,3/5⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf207 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨23/60,3/5⟩,⟨300,3888/5⟩⟩ = true := by decide +kernel

theorem checkLeaf208 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,31/160⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf209 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,31/160⟩,⟨300,4332/5⟩⟩ = true := by decide +kernel

theorem checkLeaf210 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨31/160,53/240⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
