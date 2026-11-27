import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC025
import Borcea.EndpointInnerLowBank.MiddleHalfC028

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC024 : Valid ⟨⟨0.4,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := valid_split _ .radius 0.45 MiddleHalfC025 MiddleHalfC028

end Borcea.InnerRadial
