import Borcea.EndpointHighDriftBank.M1000B0004

namespace Borcea.HighDrift.Bank1000

theorem r50 : Check ⟨⟨⟨(339/400),(173/160)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,26,0,1,(489/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r51 : Check ⟨⟨⟨(173/160),(263/200)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,27,0,1,(63/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r49 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (173/160) r50 r51

theorem r53 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,29,0,1,(1059/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r55 : Check ⟨⟨⟨(339/400),(173/160)⟩,⟨(3/4),1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,64,62,0,1,(1589/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r56 : Check ⟨⟨⟨(173/160),(263/200)⟩,⟨(3/4),1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,31,0,1,(2027/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r54 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (173/160) r55 r56

theorem r52 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(1/2),1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r53 r54

theorem r48 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) r49 r52

theorem r2 : Check ⟨⟨⟨(19/50),(263/200)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (339/400) r3 r48

end Borcea.HighDrift.Bank1000
