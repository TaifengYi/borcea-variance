import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf32 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,53/192⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf33 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨53/192,17/60⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf34 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,143/480⟩,⟨953/25,987/25⟩⟩=true := by decide +kernel

theorem belowLeaf35 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,143/480⟩,⟨987/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf36 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨143/480,5/16⟩,⟨953/25,1021/25⟩⟩=true := by decide +kernel

theorem belowLeaf37 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,5/16⟩,⟨1021/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf38 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨5/16,41/120⟩,⟨953/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf39 : Cover.leaf.check (9/2) ⟨⟨21/200,11/100⟩,⟨41/120,2/5⟩,⟨953/25,1089/25⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
