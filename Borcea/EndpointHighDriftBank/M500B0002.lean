import Borcea.EndpointHighDriftBank.M500B0001

namespace Borcea.HighDrift.Bank500

theorem r53 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,128,112,0,1,(23/250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r54 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨625,750⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,28,0,1,(23/250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r52 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Check.splitBox _ .degree 625 r53 r54

theorem r55 : Check ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,57,0,1,(1061/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r51 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (10961/25000) r52 r55

theorem r50 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (49219/50000) r51 r56

end Borcea.HighDrift.Bank500
