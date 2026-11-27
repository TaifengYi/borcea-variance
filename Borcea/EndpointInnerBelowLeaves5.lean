import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf40 : Cover.leaf.check (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨953/25,1089/25⟩⟩=true := by decide +kernel

theorem belowLeaf41 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,167/960⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf42 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨167/960,29/160⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf43 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf44 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨29/160,47/240⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf45 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨29/160,47/240⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel

theorem belowLeaf46 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,101/480⟩,⟨2087/50,1118/25⟩⟩=true := by decide +kernel

theorem belowLeaf47 : Cover.leaf.check (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,101/480⟩,⟨1118/25,477/10⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
