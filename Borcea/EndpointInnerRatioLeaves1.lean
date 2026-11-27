import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf008 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨101/480,9/40⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf009 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,223/960⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf010 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨223/960,23/96⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf011 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,23/96⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf012 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,79/320⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf013 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨79/320,61/240⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf014 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,61/240⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
