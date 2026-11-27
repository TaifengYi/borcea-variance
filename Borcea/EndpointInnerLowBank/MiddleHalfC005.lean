import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC006
import Borcea.EndpointInnerLowBank.MiddleHalfC007

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC005 : Valid ⟨⟨0.4,0.425⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := valid_split _ .degree 350.5 MiddleHalfC006 MiddleHalfC007

end Borcea.InnerRadial
