import Borcea.EndpointInnerRatioReplay
namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checkLeaf000 : Cover.leaf.check (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,167/960⟩,⟨791/20,343/8⟩⟩ = true := by decide +kernel
end Borcea.InnerRatioGrid
