import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf0 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,167/960⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf1 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨167/960,29/160⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf2 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf3 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,181/960⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf4 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨181/960,47/240⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf5 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,47/240⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf6 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,13/64⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf7 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨13/64,101/480⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
