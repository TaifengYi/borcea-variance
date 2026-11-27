import Borcea.EndpointHighDriftBank.M500B0018
import Borcea.EndpointHighDriftBank.M500B0021

namespace Borcea.HighDrift.Bank500

theorem r1 : Check ⟨⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (263/200) r2 r191

end Borcea.HighDrift.Bank500
