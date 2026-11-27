import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC022
import Borcea.EndpointInnerLowBank.MiddleHalfC023

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC021 : Valid ⟨⟨0.45,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ := valid_split _ .degree 400.5 MiddleHalfC022 MiddleHalfC023

end Borcea.InnerRadial
