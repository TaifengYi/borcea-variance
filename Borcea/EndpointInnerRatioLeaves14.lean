import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf099 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,29/160⟩,⟨5647/100,5129/80⟩⟩ = true := by decide +kernel

theorem checkLeaf100 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨29/160,47/240⟩,⟨5647/100,5129/80⟩⟩ = true := by decide +kernel

theorem checkLeaf101 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨5129/80,14351/200⟩⟩ = true := by decide +kernel

theorem checkLeaf102 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,101/480⟩,⟨5647/100,14351/200⟩⟩ = true := by decide +kernel

theorem checkLeaf103 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨101/480,9/40⟩,⟨5647/100,14351/200⟩⟩ = true := by decide +kernel

theorem checkLeaf104 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,23/96⟩,⟨5647/100,14351/200⟩⟩ = true := by decide +kernel

theorem checkLeaf105 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨5647/100,5129/80⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
