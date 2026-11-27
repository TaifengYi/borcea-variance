import Borcea.EndpointHighDriftLight

namespace Borcea.HighDrift.Light.L399

set_option maxHeartbeats 0

theorem n240 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,26,0,1,(821/10000),0,1⟩ := by decide +kernel

theorem n241 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,29,0,1,(77/625),0,1⟩ := by decide +kernel

theorem n242 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,29,0,1,(557/5000),0,1⟩ := by decide +kernel

theorem n247 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,(909/1000),(1643/10000),0,1⟩ := by decide +kernel

theorem n249 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,(491/500),(493/2000),0,1⟩ := by decide +kernel

theorem n251 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(719/2500),0,1⟩ := by decide +kernel

end Borcea.HighDrift.Light.L399
