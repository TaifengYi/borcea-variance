import Borcea.EndpointHighDriftBank.M500B0020

namespace Borcea.HighDrift.Bank500

theorem r195 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨0,(1/8)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.void _ 0 (by decide +kernel) (by decide +kernel)

theorem r197 : Check ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,16,10,0,1,(253/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r198 : Check ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,22,0,1,(1/20),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r196 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (1239/800) r197 r198

theorem r194 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨0,(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/8) r195 r196

theorem r200 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨0,(1/8)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,16,8,0,1,(421/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r201 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,64,48,0,1,(557/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r199 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨0,(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/8) r200 r201

theorem r193 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨0,(1/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) r194 r199

theorem r203 : Check ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,128,113,0,1,(821/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r204 : Check ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,29,0,1,(557/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r202 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (713/400) r203 r204

theorem r192 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/4) r193 r202

theorem r191 : Check ⟨⟨⟨(263/200),(9/4)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) r192 r205

end Borcea.HighDrift.Bank500
