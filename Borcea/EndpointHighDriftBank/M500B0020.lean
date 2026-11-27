import Borcea.EndpointHighDriftBank.M500B0019

namespace Borcea.HighDrift.Bank500

theorem r234 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,30,0,1,(1643/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r236 : Check ⟨⟨⟨(263/200),(1239/800)⟩,⟨(3/4),1⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,31,0,1,(493/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r237 : Check ⟨⟨⟨(1239/800),(713/400)⟩,⟨(3/4),1⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r235 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),1⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (1239/800) r236 r237

theorem r233 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),1⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r234 r235

theorem r239 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,61,0,1,(557/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r240 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r238 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),1⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r239 r240

theorem r232 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(3/4),(23/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) r233 r238

theorem r241 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(23/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r231 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (23/20) r232 r241

theorem r205 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (3/4) r206 r231

end Borcea.HighDrift.Bank500
