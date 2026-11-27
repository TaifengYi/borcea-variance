import Borcea.EndpointHighDriftBank.M1000B0003

namespace Borcea.HighDrift.Bank1000

theorem r44 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,128,93,0,1,(139/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r46 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,14,0,1,(237/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r47 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,32,0,1,(89/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r45 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/2),1⟩,⟨(3/4),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r46 r47

theorem r43 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,1⟩,⟨(3/4),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) r44 r45

theorem r3 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (3/4) r4 r43

end Borcea.HighDrift.Bank1000
