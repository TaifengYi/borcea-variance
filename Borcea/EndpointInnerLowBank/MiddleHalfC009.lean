import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC010
import Borcea.EndpointInnerLowBank.MiddleHalfC011

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC009 : Valid ⟨⟨0.4,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ := valid_split _ .degree 350.5 MiddleHalfC010 MiddleHalfC011

end Borcea.InnerRadial
