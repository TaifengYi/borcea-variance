import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf16 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨987/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf17 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel

theorem belowLeaf18 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨987/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf19 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf20 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf21 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,33/128⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel

theorem belowLeaf22 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨33/128,251/960⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel

theorem belowLeaf23 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,251/960⟩,⟨987/25,1021/25⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
