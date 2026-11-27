import Borcea.EndpointHighDriftBank.M500B0014

namespace Borcea.HighDrift.Bank500

theorem r161 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,13,0,1,(237/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r163 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,8,7,0,1,(89/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r164 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),1⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,32,0,1,(831/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r162 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r163 r164

theorem r160 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r161 r162

theorem r165 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),1⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,32,0,1,(767/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r159 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/2),1⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (491/800) r160 r165

theorem r15 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/2),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (3/4) r16 r159

end Borcea.HighDrift.Bank500
