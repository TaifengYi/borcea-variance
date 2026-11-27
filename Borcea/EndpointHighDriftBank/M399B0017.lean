import Borcea.EndpointHighDriftLight

namespace Borcea.HighDrift.Light.L399

set_option maxHeartbeats 0

theorem n211 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,27,0,1,(79/2000),0,1⟩ := by decide +kernel

theorem n214 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,57,0,1,(1059/10000),0,1⟩ := by decide +kernel

theorem n215 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,29,0,1,(1351/10000),0,1⟩ := by decide +kernel

theorem n217 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,29,0,1,(1589/10000),0,1⟩ := by decide +kernel

theorem n219 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,29,0,1,(1853/10000),0,1⟩ := by decide +kernel

theorem n221 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),4⟩,⟨399,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,60,0,1,(993/5000),0,1⟩ := by decide +kernel

end Borcea.HighDrift.Light.L399
