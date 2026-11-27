import Borcea.EndpointHighDriftLight

namespace Borcea.HighDrift.Light.L399

set_option maxHeartbeats 0

theorem n150 : priced ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,13,0,1,(89/1250),0,1⟩ := by decide +kernel

theorem n153 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,8,6,0,1,(831/10000),0,1⟩ := by decide +kernel

theorem n155 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,2⟩ ⟨.split,64,60,0,1,(899/10000),(9/50),(417/1000)⟩ := by decide +kernel

theorem n156 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨399,500⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,64,61,0,1,(89/1000),0,1⟩ := by decide +kernel

theorem n157 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,32,31,0,1,(543/5000),0,1⟩ := by decide +kernel

theorem n162 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,26,(29/40),(909/1000),(403/5000),0,1⟩ := by decide +kernel

end Borcea.HighDrift.Light.L399
