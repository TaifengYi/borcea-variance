import Borcea.EndpointHighDriftBank.M500B0009

namespace Borcea.HighDrift.Bank500

theorem r96 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,24,(33/40),(909/1000),(323/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r97 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,13,(61/80),(909/1000),(361/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r95 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r96 r97

theorem r94 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r95 r98

end Borcea.HighDrift.Bank500
