import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleHalfC016
import Borcea.EndpointInnerLowBank.MiddleHalfC019

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleHalfC015 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := valid_split _ .ratio 0.258333 MiddleHalfC016 MiddleHalfC019

end Borcea.InnerRadial
