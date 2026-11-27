import Borcea.EndpointHighDriftBank.M1000B0005

namespace Borcea.HighDrift.Bank1000

theorem r60 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨0,(1/4)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,16,11,0,1,(53/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r61 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨0,(1/4)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,16,12,0,1,(421/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r59 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨0,(1/4)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) r60 r61

theorem r62 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,29,0,1,(821/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r58 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/4) r59 r62

theorem r64 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,61,0,1,(1643/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r66 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,31,0,1,(493/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r67 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(7/8),1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,126,0,1,(719/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r65 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(3/4),1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r66 r67

theorem r63 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r64 r65

theorem r57 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) r58 r63

theorem r1 : Check ⟨⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (263/200) r2 r57

end Borcea.HighDrift.Bank1000
