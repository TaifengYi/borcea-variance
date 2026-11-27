import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC001
import Borcea.EndpointInnerLowBank.MiddleHalfC024

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC000 : Valid ⟨⟨0.4,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0,1⟩⟩ := valid_split _ .det 0.03 MiddleHalfC001 MiddleHalfC024

end Borcea.InnerRadial
