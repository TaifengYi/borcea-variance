import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf155 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,11/40⟩,⟨22539/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf156 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨11/40,23/60⟩,⟨22539/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf157 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨23/60,3/5⟩,⟨22539/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf158 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨300,1728/5⟩⟩ = true := by decide +kernel

theorem checkLeaf159 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,31/160⟩,⟨7031/50,22031/100⟩⟩ = true := by decide +kernel

theorem checkLeaf160 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨31/160,53/240⟩,⟨7031/50,36093/200⟩⟩ = true := by decide +kernel

theorem checkLeaf161 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨31/160,53/240⟩,⟨36093/200,22031/100⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
