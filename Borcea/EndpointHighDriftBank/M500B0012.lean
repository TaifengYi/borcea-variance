import Borcea.EndpointHighDriftBank.M500B0011

namespace Borcea.HighDrift.Bank500

theorem r123 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,12,(4/5),1,(607/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r124 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,13,(29/40),1,(163/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r122 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r123 r124

theorem r126 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,13,0,1,(89/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r129 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,8,6,0,1,(831/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r131 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,2⟩ :=
  Check.ok _ ⟨.split,32,31,0,1,(909/10000),(3/20),(101/250)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r132 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.ok _ ⟨.radial,32,31,0,1,(89/1000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r130 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitD _ 2 r131 r132

theorem r128 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (15/16) r129 r130

theorem r133 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,31,0,1,(543/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r127 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r128 r133

theorem r125 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r126 r127

theorem r121 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r122 r125

theorem r17 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (11/20) r18 r121

end Borcea.HighDrift.Bank500
