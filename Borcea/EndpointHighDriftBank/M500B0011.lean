import Borcea.EndpointHighDriftBank.M500B0008
import Borcea.EndpointHighDriftBank.M500B0010

namespace Borcea.HighDrift.Bank500

theorem r18 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .degree 750 r19 r94

end Borcea.HighDrift.Bank500
