import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC003
import Borcea.EndpointInnerLowBank.MiddleHalfC012

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC002 : Valid ⟨⟨0.4,0.45⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := valid_split _ .degree 400.5 MiddleHalfC003 MiddleHalfC012

end Borcea.InnerRadial
