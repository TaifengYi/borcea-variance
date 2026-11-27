import Borcea.EndpointHighDriftBank.M500B0016
import Borcea.EndpointHighDriftBank.M500B0017

namespace Borcea.HighDrift.Bank500

theorem r2 : Check ⟨⟨⟨(19/50),(263/200)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (339/400) r3 r166

end Borcea.HighDrift.Bank500
