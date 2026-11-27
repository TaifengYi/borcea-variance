import Borcea.EndpointHighDriftBank.M500B0012
import Borcea.EndpointHighDriftBank.M500B0013

namespace Borcea.HighDrift.Bank500

theorem r16 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (491/800) r17 r134

end Borcea.HighDrift.Bank500
