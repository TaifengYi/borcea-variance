import Borcea.EndpointHighDriftLight

namespace Borcea.HighDrift.Light.L399

set_option maxHeartbeats 0

theorem n39 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,45,0,1,(831/10000),0,1⟩ := by decide +kernel

theorem n40 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,24,0,1,(959/10000),0,1⟩ := by decide +kernel

theorem n41 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,25,0,1,(543/5000),0,1⟩ := by decide +kernel

theorem n45 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,(1/2)⟩⟩,1,2⟩ ⟨.split,16,15,0,1,(1659/10000),(6/25),(46/125)⟩ := by decide +kernel

theorem n46 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,(1/2)⟩⟩,2,0⟩ ⟨.radial,32,31,0,1,(89/1000),0,1⟩ := by decide +kernel

theorem n50 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,51,0,1,(89/1000),0,1⟩ := by decide +kernel

end Borcea.HighDrift.Light.L399
