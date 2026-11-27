import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf48 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,209/960⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf49 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨209/960,9/40⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf50 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,9/40⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf51 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,223/960⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf52 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨223/960,23/96⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf53 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,23/96⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf54 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,79/320⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf55 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨79/320,61/240⟩,⟨2087/50,4323/100⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
