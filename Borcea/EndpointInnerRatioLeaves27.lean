import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf190 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨23/60,3/5⟩,⟨300,3267/5⟩⟩ = true := by decide +kernel

theorem checkLeaf191 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,31/160⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf192 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,31/160⟩,⟨300,3888/5⟩⟩ = true := by decide +kernel

theorem checkLeaf193 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨31/160,53/240⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf194 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨31/160,53/240⟩,⟨300,3888/5⟩⟩ = true := by decide +kernel

theorem checkLeaf195 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,15/64⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf196 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨15/64,119/480⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
