import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf56 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨79/320,61/240⟩,⟨4323/100,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf57 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,79/320⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf58 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨79/320,61/240⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf59 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,251/960⟩,⟨2087/50,4323/100⟩⟩=true := by decide +kernel

theorem belowLeaf60 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,251/960⟩,⟨4323/100,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf61 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨251/960,43/160⟩,⟨2087/50,4323/100⟩⟩=true := by decide +kernel

theorem belowLeaf62 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨251/960,43/160⟩,⟨4323/100,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf63 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,251/960⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
