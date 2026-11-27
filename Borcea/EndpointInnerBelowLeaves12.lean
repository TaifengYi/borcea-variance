import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem belowLeaf96 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨29/160,47/240⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf97 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨47/240,101/480⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf98 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨101/480,9/40⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf99 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,23/96⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf100 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨23/96,61/240⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf101 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,43/160⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf102 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨43/160,17/60⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel

theorem belowLeaf103 : Cover.leaf.check (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨6661/100,7613/100⟩⟩=true := by decide +kernel
end Borcea.InnerRatioGrid
