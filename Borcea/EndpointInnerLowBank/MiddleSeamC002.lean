import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleSeamC003
import Borcea.EndpointInnerLowBank.MiddleSeamC008

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleSeamC002 : Valid ⟨⟨0.38,0.4⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := valid_split _ .degree 350.5 MiddleSeamC003 MiddleSeamC008

end Borcea.InnerRadial
