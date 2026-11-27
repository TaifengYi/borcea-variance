import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC017
import Borcea.EndpointInnerLowBank.MiddleHalfC018

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC016 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ := valid_split _ .radius 0.475 MiddleHalfC017 MiddleHalfC018

end Borcea.InnerRadial
