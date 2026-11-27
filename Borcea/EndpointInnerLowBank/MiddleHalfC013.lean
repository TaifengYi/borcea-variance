import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC014
import Borcea.EndpointInnerLowBank.MiddleHalfC021

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC013 : Valid ⟨⟨0.45,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := valid_split _ .det 0.0009 MiddleHalfC014 MiddleHalfC021

end Borcea.InnerRadial
