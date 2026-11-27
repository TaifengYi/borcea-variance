import Borcea.EndpointHighDriftBank.M500B0006

namespace Borcea.HighDrift.Bank500

theorem r30 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,128,87,0,(491/500),(89/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r31 : Check ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,24,0,(491/500),(411/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r29 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (10961/25000) r30 r31

theorem r32 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,25,0,(491/500),(931/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r28 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r29 r32

theorem r27 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r28 r33

end Borcea.HighDrift.Bank500
