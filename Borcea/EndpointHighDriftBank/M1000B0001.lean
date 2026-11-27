import Borcea.EndpointHighDriftRows

namespace Borcea.HighDrift.Bank1000

theorem r11 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,24,(4/5),1,(607/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r12 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,13,(29/40),1,(163/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r10 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r11 r12

theorem r14 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,50,0,1,(89/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r16 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,25,0,1,(831/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r19 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,28,0,1,(89/1000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r21 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,58,0,1,(23/250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r24 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,59,0,1,(187/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r25 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,15,0,1,(611/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r23 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r24 r25

theorem r28 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(99219/100000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,2⟩ :=
  Check.ok _ ⟨.radial,64,59,0,1,(1689/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r30 : Check ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(99219/100000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.ok _ ⟨.radial,128,121,0,1,(471/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r31 : Check ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(99219/100000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.ok _ ⟨.radial,64,61,0,1,(1087/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r29 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(99219/100000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.splitBox _ .radius (10961/25000) r30 r31

theorem r27 : Check ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(99219/100000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitD _ 2 r28 r29

theorem r32 : Check ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(99219/100000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,123,0,1,(77/625),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r26 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(99219/100000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (6211/12500) r27 r32

theorem r22 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (99219/100000) r23 r26

theorem r20 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (49219/50000) r21 r22

theorem r18 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (31/32) r19 r20

theorem r33 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,32,0,1,(89/1000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r17 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(15/16),1⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (11/20) r18 r33

theorem r15 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (15/16) r16 r17

theorem r13 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),1⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r14 r15

theorem r9 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r10 r13

end Borcea.HighDrift.Bank1000
