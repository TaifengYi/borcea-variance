import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC002
import Borcea.EndpointInnerLowBank.MiddleHalfC013

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC001 : Valid ⟨⟨0.4,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := valid_split _ .radius 0.45 MiddleHalfC002 MiddleHalfC013

end Borcea.InnerRadial
