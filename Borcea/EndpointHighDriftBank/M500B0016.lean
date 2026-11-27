import Borcea.EndpointHighDriftBank.M500B0015

namespace Borcea.HighDrift.Bank500

theorem r5 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.void _ 0 (by decide +kernel) (by decide +kernel)

theorem r8 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.void _ (29/40) (by decide +kernel) (by decide +kernel)

theorem r10 : Check ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,64,43,(13/20),(867/1000),(81/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r11 : Check ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,64,47,(3/5),(867/1000),(657/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r9 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (73063/100000) r10 r11

theorem r7 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (491/800) r8 r9

theorem r13 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,16,10,0,1,(91/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r14 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,8,6,0,1,(449/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r12 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (491/800) r13 r14

theorem r6 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (3/4) r7 r12

theorem r4 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/4) r5 r6

theorem r3 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) r4 r15

end Borcea.HighDrift.Bank500
