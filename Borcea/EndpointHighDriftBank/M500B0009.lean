import Borcea.EndpointHighDriftRows

namespace Borcea.HighDrift.Bank500

theorem r100 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,24,0,(491/500),(89/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r101 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,13,0,(491/500),(931/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r99 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r100 r101

theorem r103 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,26,0,1,(831/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r105 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,55,0,1,(89/1000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r108 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,29,0,1,(23/250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r109 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,29,0,1,(1203/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r107 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r108 r109

theorem r112 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,2⟩ :=
  Check.ok _ ⟨.split,64,59,0,1,(1683/10000),(21/100),(347/1000)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r115 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,2,4⟩ :=
  Check.ok _ ⟨.radial,32,29,0,1,(207/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r116 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,4,0⟩ :=
  Check.ok _ ⟨.radial,128,119,0,1,(187/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r114 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.splitD _ 4 r115 r116

theorem r117 : Check ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.ok _ ⟨.radial,128,121,0,1,(539/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r113 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.splitBox _ .radius (10961/25000) r114 r117

theorem r111 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitD _ 2 r112 r113

theorem r119 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,2⟩ :=
  Check.ok _ ⟨.radial,32,30,0,1,(2209/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r120 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.ok _ ⟨.radial,64,61,0,1,(611/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r118 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitD _ 2 r119 r120

theorem r110 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r111 r118

theorem r106 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (49219/50000) r107 r110

theorem r104 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (31/32) r105 r106

theorem r102 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (15/16) r103 r104

theorem r98 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r99 r102

end Borcea.HighDrift.Bank500
