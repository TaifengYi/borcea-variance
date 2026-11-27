import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf015 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,251/960⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf016 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨251/960,43/160⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf017 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf018 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,53/192⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf019 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨53/192,17/60⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf020 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf021 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,5/16⟩,⟨791/20,3297/80⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
