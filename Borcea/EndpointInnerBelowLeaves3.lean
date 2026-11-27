import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf24 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨251/960,43/160⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel

theorem belowLeaf25 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨251/960,43/160⟩,⟨987/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf26 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,251/960⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf27 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨251/960,43/160⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf28 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,53/192⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel

theorem belowLeaf29 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,53/192⟩,⟨987/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf30 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨53/192,17/60⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel

theorem belowLeaf31 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨53/192,17/60⟩,⟨987/25,1021/25⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
