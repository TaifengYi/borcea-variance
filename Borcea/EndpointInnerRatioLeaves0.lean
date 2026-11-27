import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf001 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨167/960,29/160⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf002 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,29/160⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf003 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨29/160,47/240⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf004 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨29/160,47/240⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf005 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,101/480⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

theorem checkLeaf006 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,101/480⟩,⟨343/8,231/5⟩⟩ = true := by decide +kernel

theorem checkLeaf007 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨101/480,9/40⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
