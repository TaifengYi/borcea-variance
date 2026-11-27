import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf085 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨477/10,4203/80⟩⟩ = true := by decide +kernel

theorem checkLeaf086 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨4203/80,459/8⟩⟩ = true := by decide +kernel

theorem checkLeaf087 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,47/240⟩,⟨459/8,1341/20⟩⟩ = true := by decide +kernel

theorem checkLeaf088 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,9/40⟩,⟨459/8,1341/20⟩⟩ = true := by decide +kernel

theorem checkLeaf089 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,61/240⟩,⟨459/8,1341/20⟩⟩ = true := by decide +kernel

theorem checkLeaf090 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,17/60⟩,⟨459/8,1341/20⟩⟩ = true := by decide +kernel

theorem checkLeaf091 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨459/8,1341/20⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
