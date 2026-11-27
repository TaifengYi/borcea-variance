import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf064 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨4719/100,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf065 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

theorem checkLeaf066 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,47/240⟩,⟨1452/25,363/5⟩⟩ = true := by decide +kernel

theorem checkLeaf067 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,9/40⟩,⟨1452/25,363/5⟩⟩ = true := by decide +kernel

theorem checkLeaf068 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,61/240⟩,⟨1452/25,363/5⟩⟩ = true := by decide +kernel

theorem checkLeaf069 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,17/60⟩,⟨1452/25,363/5⟩⟩ = true := by decide +kernel

theorem checkLeaf070 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨1452/25,363/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
