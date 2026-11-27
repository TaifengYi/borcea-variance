import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleSeamC004
import Borcea.EndpointInnerLowBank.MiddleSeamC007

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleSeamC003 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := valid_split _ .ratio 0.258333 MiddleSeamC004 MiddleSeamC007

end Borcea.InnerRadial
