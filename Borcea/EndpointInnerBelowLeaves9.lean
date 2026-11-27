import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf72 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨41/120,2/5⟩,⟨2087/50,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf73 : Cover.leaf.check (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨2087/50,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf74 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,29/160⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf75 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,29/160⟩,⟨2647/50,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf76 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨29/160,47/240⟩,⟨4941/100,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf77 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,101/480⟩,⟨4941/100,5647/100⟩⟩=true := by decide +kernel

theorem belowLeaf78 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨101/480,9/40⟩,⟨4941/100,2647/50⟩⟩=true := by decide +kernel

theorem belowLeaf79 : Cover.leaf.check (9/2) ⟨⟨3/25,7/50⟩,⟨101/480,9/40⟩,⟨2647/50,5647/100⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
