import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf036 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,47/240⟩,⟨119/2,1323/20⟩⟩ = true := by decide +kernel

theorem checkLeaf037 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,9/40⟩,⟨1057/20,1323/20⟩⟩ = true := by decide +kernel

theorem checkLeaf038 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,61/240⟩,⟨1057/20,1323/20⟩⟩ = true := by decide +kernel

theorem checkLeaf039 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨1057/20,1323/20⟩⟩ = true := by decide +kernel

theorem checkLeaf040 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨1057/20,1323/20⟩⟩ = true := by decide +kernel

theorem checkLeaf041 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨1057/20,1323/20⟩⟩ = true := by decide +kernel

theorem checkLeaf042 : Cover.leaf.check (7/2) ⟨⟨1/10,21/200⟩,⟨2/5,3/5⟩,⟨791/20,1057/20⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
