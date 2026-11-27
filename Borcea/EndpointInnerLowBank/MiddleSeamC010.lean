import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleSeamC011
import Borcea.EndpointInnerLowBank.MiddleSeamC012

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleSeamC010 : Valid ⟨⟨0.38,0.4⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := valid_split _ .degree 400.5 MiddleSeamC011 MiddleSeamC012

end Borcea.InnerRadial
