import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf022 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,5/16⟩,⟨3297/80,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf023 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨5/16,41/120⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf024 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨41/120,2/5⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf025 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf026 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,29/160⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf027 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨29/160,47/240⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

theorem checkLeaf028 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,101/480⟩,⟨231/5,1057/20⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
