import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf112 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨31/160,53/240⟩,⟨13193/100,7539/50⟩⟩=true := by decide +kernel

theorem belowLeaf113 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨53/240,11/40⟩,⟨13193/100,7539/50⟩⟩=true := by decide +kernel

theorem belowLeaf114 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨11/40,23/60⟩,⟨13193/100,7539/50⟩⟩=true := by decide +kernel

theorem belowLeaf115 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨23/60,3/5⟩,⟨13193/100,7539/50⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
