import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf162 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,119/480⟩,⟨7031/50,36093/200⟩⟩ = true := by decide +kernel

theorem checkLeaf163 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨119/480,11/40⟩,⟨7031/50,36093/200⟩⟩ = true := by decide +kernel

theorem checkLeaf164 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,11/40⟩,⟨36093/200,22031/100⟩⟩ = true := by decide +kernel

theorem checkLeaf165 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨11/40,23/60⟩,⟨7031/50,22031/100⟩⟩ = true := by decide +kernel

theorem checkLeaf166 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨23/60,3/5⟩,⟨7031/50,22031/100⟩⟩ = true := by decide +kernel

theorem checkLeaf167 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,53/240⟩,⟨22031/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf168 : Cover.leaf.check (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,11/40⟩,⟨22031/100,300⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
