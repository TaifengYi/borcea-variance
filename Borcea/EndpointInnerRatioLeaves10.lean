import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf071 : Cover.leaf.check (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨1089/25,1452/25⟩⟩ = true := by decide +kernel

theorem checkLeaf072 : Cover.leaf.check (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨1452/25,363/5⟩⟩ = true := by decide +kernel

theorem checkLeaf073 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨477/10,4203/80⟩⟩ = true := by decide +kernel

theorem checkLeaf074 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨4203/80,459/8⟩⟩ = true := by decide +kernel

theorem checkLeaf075 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨29/160,47/240⟩,⟨477/10,459/8⟩⟩ = true := by decide +kernel

theorem checkLeaf076 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,101/480⟩,⟨477/10,459/8⟩⟩ = true := by decide +kernel

theorem checkLeaf077 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,9/40⟩,⟨477/10,459/8⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
