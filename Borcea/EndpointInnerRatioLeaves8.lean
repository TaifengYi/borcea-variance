import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf057 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨1089/25,4719/100⟩⟩ = true := by decide +kernel

theorem checkLeaf058 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨4719/100,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf059 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨1089/25,4719/100⟩⟩ = true := by decide +kernel

theorem checkLeaf060 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨4719/100,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf061 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

theorem checkLeaf062 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

theorem checkLeaf063 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨1089/25,4719/100⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
