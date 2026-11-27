import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf64 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨251/960,43/160⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf65 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,53/192⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf66 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨53/192,17/60⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf67 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf68 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,143/480⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf69 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨143/480,5/16⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf70 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,5/16⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf71 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨5/16,41/120⟩,⟨2087/50,477/10⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
