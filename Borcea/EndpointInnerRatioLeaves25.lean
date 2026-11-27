import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf176 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨31/160,199/960⟩,⟨4432/25,300⟩⟩ = true := by decide +kernel

theorem checkLeaf177 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨199/960,53/240⟩,⟨4432/25,300⟩⟩ = true := by decide +kernel

theorem checkLeaf178 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨31/160,53/240⟩,⟨300,3267/5⟩⟩ = true := by decide +kernel

theorem checkLeaf179 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,15/64⟩,⟨4432/25,5966/25⟩⟩ = true := by decide +kernel

theorem checkLeaf180 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨15/64,119/480⟩,⟨4432/25,5966/25⟩⟩ = true := by decide +kernel

theorem checkLeaf181 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,119/480⟩,⟨5966/25,300⟩⟩ = true := by decide +kernel

theorem checkLeaf182 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨119/480,11/40⟩,⟨4432/25,5966/25⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
