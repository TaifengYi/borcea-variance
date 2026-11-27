import Borcea.EndpointHighDriftBank.M1000B0002

namespace Borcea.HighDrift.Bank1000

theorem r6 : Check ⟨⟨⟨(19/50),(491/800)⟩,⟨0,(1/2)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.void _ (29/40) (by decide +kernel) (by decide +kernel)

theorem r7 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨0,(1/2)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,23,(3/5),(867/1000),(69/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r5 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,(1/2)⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (491/800) r6 r7

theorem r4 : Check ⟨⟨⟨(19/50),(339/400)⟩,⟨0,1⟩,⟨(7/20),(3/4)⟩,⟨1000,2000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) r5 r8

end Borcea.HighDrift.Bank1000
