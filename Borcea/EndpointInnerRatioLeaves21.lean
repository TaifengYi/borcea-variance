import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf148 : Cover.leaf.check (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨11097/100,35097/200⟩⟩ = true := by decide +kernel

theorem checkLeaf149 : Cover.leaf.check (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨35097/200,240⟩⟩ = true := by decide +kernel

theorem checkLeaf150 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,31/160⟩,⟨7539/50,22539/100⟩⟩ = true := by decide +kernel

theorem checkLeaf151 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨31/160,53/240⟩,⟨7539/50,22539/100⟩⟩ = true := by decide +kernel

theorem checkLeaf152 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨53/240,11/40⟩,⟨7539/50,22539/100⟩⟩ = true := by decide +kernel

theorem checkLeaf153 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨11/40,23/60⟩,⟨7539/50,22539/100⟩⟩ = true := by decide +kernel

theorem checkLeaf154 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨23/60,3/5⟩,⟨7539/50,22539/100⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
