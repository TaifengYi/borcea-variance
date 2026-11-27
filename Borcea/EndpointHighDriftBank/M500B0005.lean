import Borcea.EndpointHighDriftBank.M500B0004

namespace Borcea.HighDrift.Bank500

theorem r42 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,51,0,1,(89/1000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r43 : Check ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,27,0,1,(1027/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r41 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (10961/25000) r42 r43

theorem r44 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,28,0,1,(291/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r40 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r41 r44

theorem r39 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (31/32) r40 r45

end Borcea.HighDrift.Bank500
