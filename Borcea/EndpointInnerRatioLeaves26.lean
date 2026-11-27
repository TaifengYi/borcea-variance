import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf183 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨119/480,11/40⟩,⟨5966/25,300⟩⟩ = true := by decide +kernel

theorem checkLeaf184 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,11/40⟩,⟨300,3267/5⟩⟩ = true := by decide +kernel

theorem checkLeaf185 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,79/240⟩,⟨4432/25,5966/25⟩⟩ = true := by decide +kernel

theorem checkLeaf186 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,79/240⟩,⟨5966/25,300⟩⟩ = true := by decide +kernel

theorem checkLeaf187 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨79/240,23/60⟩,⟨4432/25,300⟩⟩ = true := by decide +kernel

theorem checkLeaf188 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,23/60⟩,⟨300,3267/5⟩⟩ = true := by decide +kernel

theorem checkLeaf189 : Cover.leaf.check (11/2) ⟨⟨7/25,33/100⟩,⟨23/60,3/5⟩,⟨4432/25,300⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
