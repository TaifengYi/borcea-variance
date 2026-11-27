import Borcea.EndpointHighDriftRows

namespace Borcea.HighDrift.Bank500

theorem r209 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,30,0,(909/1000),(1643/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r211 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,15,0,(491/500),(493/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r212 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,125,0,1,(719/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r210 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r211 r212

theorem r208 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r209 r210

theorem r214 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,61,0,(909/1000),(557/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r216 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,31,0,(491/500),(1671/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r217 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,126,0,1,(3899/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r215 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r216 r217

theorem r213 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r214 r215

theorem r207 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) r208 r213

theorem r220 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,30,0,1,(1643/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r222 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,16,15,0,1,(493/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r223 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,125,0,1,(719/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r221 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r222 r223

theorem r219 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r220 r221

theorem r225 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,61,0,1,(557/2500),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r228 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(13/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,31,0,1,(1671/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r229 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(7/8),1⟩,⟨(11/20),(13/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,126,0,1,(3899/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r227 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(11/20),(13/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r228 r229

theorem r230 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(13/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.energy _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r226 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (13/20) r227 r230

theorem r224 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r225 r226

theorem r218 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) r219 r224

theorem r206 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (11/20) r207 r218

end Borcea.HighDrift.Bank500
