import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC026
import Borcea.EndpointInnerLowBank.MiddleHalfC027

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC025 : Valid ⟨⟨0.4,0.45⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := valid_split _ .degree 400.5 MiddleHalfC026 MiddleHalfC027

end Borcea.InnerRadial
