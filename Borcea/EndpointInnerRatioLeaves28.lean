import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem checkLeaf197 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨119/480,251/960⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf198 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨251/960,11/40⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf199 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,119/480⟩,⟨300,2694/5⟩⟩ = true := by decide +kernel

theorem checkLeaf200 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,119/480⟩,⟨2694/5,3888/5⟩⟩ = true := by decide +kernel

theorem checkLeaf201 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨119/480,11/40⟩,⟨300,3888/5⟩⟩ = true := by decide +kernel

theorem checkLeaf202 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨11/40,79/240⟩,⟨23551/100,300⟩⟩ = true := by decide +kernel

theorem checkLeaf203 : Cover.leaf.check (11/2) ⟨⟨33/100,9/25⟩,⟨11/40,79/240⟩,⟨300,3888/5⟩⟩ = true := by decide +kernel

end Borcea.InnerRatioGrid
