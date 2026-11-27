import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC015
import Borcea.EndpointInnerLowBank.MiddleHalfC020

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC014 : Valid ⟨⟨0.45,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := valid_split _ .degree 400.5 MiddleHalfC015 MiddleHalfC020

end Borcea.InnerRadial
