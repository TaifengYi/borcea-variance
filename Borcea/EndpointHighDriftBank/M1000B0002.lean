import Borcea.EndpointHighDriftBank.M1000B0001

namespace Borcea.HighDrift.Bank1000

theorem r36 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,14,0,(909/1000),(767/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r38 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,14,0,(491/500),(23/200),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r40 : Check ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,123,0,1,(671/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r41 : Check ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,31,0,1,(799/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r39 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (73063/100000) r40 r41

theorem r37 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r38 r39

theorem r35 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r36 r37

theorem r42 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,32,0,1,(767/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r34 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (11/20) r35 r42

theorem r8 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (491/800) r9 r34

end Borcea.HighDrift.Bank1000
