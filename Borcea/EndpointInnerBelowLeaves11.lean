import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf88 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨43/160,17/60⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf89 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨43/160,17/60⟩,⟨2647/50,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf90 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,5/16⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf91 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,5/16⟩,⟨2647/50,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf92 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨5/16,41/120⟩,⟨4941/100,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf93 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨41/120,2/5⟩,⟨4941/100,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf94 : Cover.leaf.check (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨4941/100,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf95 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,29/160⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
