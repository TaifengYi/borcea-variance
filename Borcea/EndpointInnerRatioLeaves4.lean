import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf029 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨101/480,9/40⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf030 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,23/96⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf031 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,61/240⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf032 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf033 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf034 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf035 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,47/240⟩,⟨1057/20,119/2⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
