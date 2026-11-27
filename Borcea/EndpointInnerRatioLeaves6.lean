import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf043 : Cover.leaf.check (7/2) ⟨⟨1/10,21/200⟩,⟨2/5,3/5⟩,⟨1057/20,1323/20⟩⟩ = true := by decide +kernel

theorem checkLeaf044 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨1089/25,4719/100⟩⟩ = true := by decide +kernel

theorem checkLeaf045 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨4719/100,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf046 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,47/240⟩,⟨1089/25,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf047 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,47/240⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

theorem checkLeaf048 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨1089/25,2541/50⟩⟩ = true := by decide +kernel

theorem checkLeaf049 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨2541/50,1452/25⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
