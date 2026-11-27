import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf050 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨1089/25,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf051 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

theorem checkLeaf052 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨1089/25,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf053 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

theorem checkLeaf054 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨1089/25,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf055 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨1089/25,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf056 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,61/240⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
