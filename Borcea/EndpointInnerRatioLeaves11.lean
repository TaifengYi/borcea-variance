import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf078 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,23/96⟩,⟨477/10,459/8⟩⟩ = true := by decide +kernel

theorem checkLeaf079 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨477/10,4203/80⟩⟩ = true := by decide +kernel

theorem checkLeaf080 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨4203/80,459/8⟩⟩ = true := by decide +kernel

theorem checkLeaf081 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨477/10,4203/80⟩⟩ = true := by decide +kernel

theorem checkLeaf082 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨4203/80,459/8⟩⟩ = true := by decide +kernel

theorem checkLeaf083 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨477/10,4203/80⟩⟩ = true := by decide +kernel

theorem checkLeaf084 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨4203/80,459/8⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
