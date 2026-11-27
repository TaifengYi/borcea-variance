import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC004
import Borcea.EndpointInnerLowBank.MiddleHalfC009

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC003 : Valid ⟨⟨0.4,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := valid_split _ .det 0.0009 MiddleHalfC004 MiddleHalfC009

end Borcea.InnerRadial
