import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf106 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨5129/80,14351/200⟩⟩ = true := by decide +kernel

theorem checkLeaf107 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,43/160⟩,⟨5647/100,5129/80⟩⟩ = true := by decide +kernel

theorem checkLeaf108 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨43/160,17/60⟩,⟨5647/100,5129/80⟩⟩ = true := by decide +kernel

theorem checkLeaf109 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨5129/80,14351/200⟩⟩ = true := by decide +kernel

theorem checkLeaf110 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨5647/100,5129/80⟩⟩ = true := by decide +kernel

theorem checkLeaf111 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨5129/80,14351/200⟩⟩ = true := by decide +kernel

theorem checkLeaf112 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨14351/200,2176/25⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
