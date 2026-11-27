import Borcea.EndpointHighDriftLight

namespace Borcea.HighDrift.Light.L399

set_option maxHeartbeats 0

theorem n10 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(3/4)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,22,(13/20),(867/1000),(81/1250),0,1⟩ := by decide +kernel

theorem n11 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(3/4)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,47,(3/5),(867/1000),(657/10000),0,1⟩ := by decide +kernel

theorem n13 : priced ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,16,10,0,1,(91/2500),0,1⟩ := by decide +kernel

theorem n14 : priced ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,8,6,0,1,(449/10000),0,1⟩ := by decide +kernel

theorem n23 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,44,(69/80),(909/1000),(353/5000),0,1⟩ := by decide +kernel

theorem n24 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,47,(33/40),(909/1000),(373/5000),0,1⟩ := by decide +kernel

end Borcea.HighDrift.Light.L399
