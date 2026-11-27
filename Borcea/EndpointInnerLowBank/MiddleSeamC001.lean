import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleSeamC002
import Borcea.EndpointInnerLowBank.MiddleSeamC009

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleSeamC001 : Valid ⟨⟨0.38,0.4⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := valid_split _ .degree 400.5 MiddleSeamC002 MiddleSeamC009

end Borcea.InnerRadial
