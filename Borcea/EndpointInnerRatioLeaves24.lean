import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf169 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨11/40,23/60⟩,⟨22031/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf170 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨23/60,3/5⟩,⟨22031/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf171 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,11/40⟩,⟨300,47041/100⟩⟩ = true := by decide +kernel

theorem checkLeaf172 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨11/40,23/60⟩,⟨300,47041/100⟩⟩ = true := by decide +kernel

theorem checkLeaf173 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨23/60,3/5⟩,⟨300,47041/100⟩⟩ = true := by decide +kernel

theorem checkLeaf174 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,31/160⟩,⟨4432/25,300⟩⟩ = true := by decide +kernel

theorem checkLeaf175 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,31/160⟩,⟨300,3267/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
