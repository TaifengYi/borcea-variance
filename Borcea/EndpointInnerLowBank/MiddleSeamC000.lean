import Borcea.EndpointInnerLowBlocks
import Borcea.EndpointInnerLowBank.MiddleSeamC001
import Borcea.EndpointInnerLowBank.MiddleSeamC010

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem MiddleSeamC000 : Valid ⟨⟨0.38,0.4⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0,1⟩⟩ := valid_split _ .det 0.03 MiddleSeamC001 MiddleSeamC010

end Borcea.InnerRadial
