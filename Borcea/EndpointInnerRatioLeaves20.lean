import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf141 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨47/240,9/40⟩,⟨11097/100,35097/200⟩⟩ = true := by decide +kernel

theorem checkLeaf142 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨11097/100,57291/400⟩⟩ = true := by decide +kernel

theorem checkLeaf143 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨57291/400,35097/200⟩⟩ = true := by decide +kernel

theorem checkLeaf144 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨17/60,2/5⟩,⟨11097/100,35097/200⟩⟩ = true := by decide +kernel

theorem checkLeaf145 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,9/40⟩,⟨35097/200,240⟩⟩ = true := by decide +kernel

theorem checkLeaf146 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨35097/200,240⟩⟩ = true := by decide +kernel

theorem checkLeaf147 : Cover.leaf.check (9/2) ⟨⟨17/100,1/5⟩,⟨17/60,2/5⟩,⟨35097/200,240⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
