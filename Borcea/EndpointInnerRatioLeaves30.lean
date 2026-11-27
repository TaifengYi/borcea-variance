import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf211 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨31/160,53/240⟩,⟨300,4332/5⟩⟩ = true := by decide +kernel

theorem checkLeaf212 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨53/240,15/64⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf213 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨53/240,15/64⟩,⟨300,4332/5⟩⟩ = true := by decide +kernel

theorem checkLeaf214 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,463/1920⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf215 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨463/1920,119/480⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf216 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨300,2208/5⟩⟩ = true := by decide +kernel

theorem checkLeaf217 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨2208/5,2916/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
