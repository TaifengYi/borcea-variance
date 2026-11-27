import Borcea.EndpointHighDriftBank.M500B0007

namespace Borcea.HighDrift.Bank500

theorem r22 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.void _ (33/40) (by decide +kernel) (by decide +kernel)

theorem r24 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,44,(69/80),(909/1000),(353/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r25 : Check ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,24,(33/40),(909/1000),(373/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r23 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (10961/25000) r24 r25

theorem r21 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (5/8) r22 r23

theorem r26 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,128,100,(61/80),(909/1000),(361/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r20 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r21 r26

theorem r19 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r20 r27

end Borcea.HighDrift.Bank500
