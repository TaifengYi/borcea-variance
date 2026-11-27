import Borcea.EndpointHighDriftBank.M500B0003

namespace Borcea.HighDrift.Bank500

theorem r88 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,2⟩ :=
  Check.ok _ ⟨.split,64,59,0,1,(439/2000),(27/100),(87/200)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r91 : Check ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,2,4⟩ :=
  Check.ok _ ⟨.radial,32,29,0,1,(431/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r92 : Check ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,4,0⟩ :=
  Check.ok _ ⟨.radial,128,120,0,1,(1203/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r90 : Check ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.splitD _ 4 r91 r92

theorem r93 : Check ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.ok _ ⟨.radial,128,121,0,1,(84/625),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r89 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.splitBox _ .radius (13883/25000) r90 r93

theorem r87 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitD _ 2 r88 r89

theorem r45 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r46 r87

end Borcea.HighDrift.Bank500
