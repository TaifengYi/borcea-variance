import Borcea.EndpointHighDriftBank.M500B0002

namespace Borcea.HighDrift.Bank500

theorem r48 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,(1/2)⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,15,0,1,(23/250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r49 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,(1/2)⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,126,0,1,(187/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r47 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,(1/2)⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (49219/50000) r48 r49

theorem r46 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .angle (1/2) r47 r50

end Borcea.HighDrift.Bank500
