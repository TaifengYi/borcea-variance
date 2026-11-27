import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf80 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,223/960⟩,⟨4941/100,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf81 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨223/960,23/96⟩,⟨4941/100,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf82 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,79/320⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf83 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨79/320,61/240⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf84 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨2647/50,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf85 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,251/960⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf86 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨251/960,43/160⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf87 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,43/160⟩,⟨2647/50,5647/100⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
