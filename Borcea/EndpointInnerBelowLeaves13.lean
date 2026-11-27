import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf104 : Cover.leaf.check (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf105 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,47/240⟩,⟨971/10,11097/100⟩⟩=true := by decide +kernel

theorem belowLeaf106 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨47/240,9/40⟩,⟨971/10,11097/100⟩⟩=true := by decide +kernel

theorem belowLeaf107 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,61/240⟩,⟨971/10,11097/100⟩⟩=true := by decide +kernel

theorem belowLeaf108 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨61/240,17/60⟩,⟨971/10,11097/100⟩⟩=true := by decide +kernel

theorem belowLeaf109 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨17/60,2/5⟩,⟨971/10,11097/100⟩⟩=true := by decide +kernel

theorem belowLeaf110 : Cover.leaf.check (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨971/10,11097/100⟩⟩=true := by decide +kernel

theorem belowLeaf111 : Cover.leaf.check (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,31/160⟩,⟨13193/100,7539/50⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
