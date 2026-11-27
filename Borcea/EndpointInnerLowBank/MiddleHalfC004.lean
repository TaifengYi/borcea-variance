import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC005
import Borcea.EndpointInnerLowBank.MiddleHalfC008

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC004 : Valid ⟨⟨0.4,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := valid_split _ .radius 0.425 MiddleHalfC005 MiddleHalfC008

end Borcea.InnerRadial
