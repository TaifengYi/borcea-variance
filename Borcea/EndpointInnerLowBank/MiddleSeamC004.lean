import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleSeamC005
import Borcea.EndpointInnerLowBank.MiddleSeamC006

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleSeamC004 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ := valid_split _ .degree 325.5 MiddleSeamC005 MiddleSeamC006

end Borcea.InnerRadial
