import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf8 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf9 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,209/960⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf10 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨209/960,9/40⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf11 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf12 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,223/960⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf13 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨223/960,23/96⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf14 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf15 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
