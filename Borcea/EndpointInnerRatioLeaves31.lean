import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf218 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨2916/5,4332/5⟩⟩ = true := by decide +kernel

theorem checkLeaf219 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,163/640⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf220 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨163/640,251/960⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf221 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨251/960,11/40⟩,⟨27221/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf222 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨300,2208/5⟩⟩ = true := by decide +kernel

theorem checkLeaf223 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨2208/5,2916/5⟩⟩ = true := by decide +kernel

theorem checkLeaf224 : Cover.leaf.check (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨2916/5,4332/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
