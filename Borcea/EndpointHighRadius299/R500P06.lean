import Borcea.EndpointHighDriftRadiusCover
import Borcea.EndpointHighDriftLightBridge
import Borcea.EndpointHighRadius299.R500P05
import Borcea.EndpointHighRadius299.R500S4180
import Borcea.EndpointHighRadius299.R500S4219

namespace Borcea.HighDrift.R500

set_option maxRecDepth 100000

theorem q4205 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,1,(557/2500),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4205

theorem q4208 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,1,(1671/5000),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4208

theorem q4211 : Check ⟨⟨⟨(713/400),(1613/800)⟩,⟨(7/8),1⟩,⟨(11/20),(3/5)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(713/400),(1613/800)⟩,⟨(7/8),1⟩,⟨(11/20),(3/5)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,1,(3899/10000),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4211

theorem q4212 : Check ⟨⟨⟨(1613/800),(9/4)⟩,⟨(7/8),1⟩,⟨(11/20),(3/5)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q4210 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(7/8),1⟩,⟨(11/20),(3/5)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (1613/800) q4211 q4212

theorem q4213 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(7/8),1⟩,⟨(3/5),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q4209 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(7/8),1⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (3/5) q4210 q4213

theorem q4207 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) q4208 q4209

theorem q4214 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(13/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q4206 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (13/20) q4207 q4214

theorem q4204 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) q4205 q4206

theorem q4192 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) q4193 q4204

theorem q4146 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (11/20) q4147 q4192

theorem q4219 : Check ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,1,(1643/10000),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4219

theorem q4220 : Check ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(387/2000),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4220

theorem q4218 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (1239/800) q4219 q4220

theorem q4224 : Check ⟨⟨⟨(263/200),(1239/800)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(263/200),(1239/800)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(493/2000),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4224

theorem q4225 : Check ⟨⟨⟨(263/200),(1239/800)⟩,⟨(7/8),1⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(263/200),(1239/800)⟩,⟨(7/8),1⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,124,0,1,(719/2500),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4225

theorem q4223 : Check ⟨⟨⟨(263/200),(1239/800)⟩,⟨(3/4),1⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) q4224 q4225

theorem q4226 : Check ⟨⟨⟨(1239/800),(713/400)⟩,⟨(3/4),1⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q4222 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),1⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (1239/800) q4223 q4226

theorem q4227 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),1⟩,⟨(19/20),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q4221 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),1⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (19/20) q4222 q4227

theorem q4217 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),1⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) q4218 q4221

theorem q4229 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  LightBridge.ok ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,1,(557/2500),0,1⟩ (by decide +kernel) (by decide +kernel) Borcea.HighDrift.Light.R500.n4229

theorem q4230 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q4228 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),1⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) q4229 q4230

theorem q4216 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) q4217 q4228

theorem q4231 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(23/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q4215 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (23/20) q4216 q4231

theorem q4145 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (3/4) q4146 q4215

theorem q4109 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) q4110 q4145

theorem c1 : RadiusCover (1/2) ⟨⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ :=
  RadiusCover.splitBox _ .radius (263/200) c2 (RadiusCover.checked q4109)

end Borcea.HighDrift.R500
