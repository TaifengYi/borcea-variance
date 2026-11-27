import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf092 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,47/240⟩,⟨1341/20,432/5⟩⟩ = true := by decide +kernel

theorem checkLeaf093 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,9/40⟩,⟨1341/20,432/5⟩⟩ = true := by decide +kernel

theorem checkLeaf094 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,61/240⟩,⟨1341/20,432/5⟩⟩ = true := by decide +kernel

theorem checkLeaf095 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,17/60⟩,⟨1341/20,432/5⟩⟩ = true := by decide +kernel

theorem checkLeaf096 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨1341/20,432/5⟩⟩ = true := by decide +kernel

theorem checkLeaf097 : Cover.leaf.check (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨477/10,1341/20⟩⟩ = true := by decide +kernel

theorem checkLeaf098 : Cover.leaf.check (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨1341/20,432/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
