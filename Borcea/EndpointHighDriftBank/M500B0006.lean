import Borcea.EndpointHighDriftBank.M500B0005

namespace Borcea.HighDrift.Bank500

theorem r36 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨500,625⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,47,0,1,(831/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r37 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨625,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,24,0,1,(831/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r35 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .degree 625 r36 r37

theorem r38 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,13,0,1,(543/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r34 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r35 r38

theorem r33 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (15/16) r34 r39

end Borcea.HighDrift.Bank500
