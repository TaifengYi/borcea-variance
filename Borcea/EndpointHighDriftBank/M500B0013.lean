import Borcea.EndpointHighDriftRows

namespace Borcea.HighDrift.Bank500

theorem r137 : Check ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,128,105,0,(909/1000),(767/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r138 : Check ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,28,0,(909/1000),(913/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r136 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (73063/100000) r137 r138

theorem r140 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,28,0,(491/500),(23/200),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r142 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,28,0,1,(671/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r144 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,29,0,1,(719/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r146 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,128,120,0,1,(743/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r150 : Check ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,2⟩ :=
  Check.ok _ ⟨.radial,32,30,0,1,(2721/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r151 : Check ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,2,0⟩ :=
  Check.ok _ ⟨.radial,128,122,0,1,(151/1000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r149 : Check ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitD _ 2 r150 r151

theorem r152 : Check ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,64,61,0,1,(899/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r148 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨500,750⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (73063/100000) r149 r152

theorem r154 : Check ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,64,61,0,1,(151/1000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r155 : Check ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,31,0,1,(899/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r153 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (73063/100000) r154 r155

theorem r147 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .degree 750 r148 r153

theorem r145 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (49219/50000) r146 r147

theorem r143 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (31/32) r144 r145

theorem r141 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (15/16) r142 r143

theorem r139 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r140 r141

theorem r135 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),1⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r136 r139

theorem r157 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,8,7,0,1,(767/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r158 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,64,63,0,1,(23/200),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r156 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),1⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r157 r158

theorem r134 : Check ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (11/20) r135 r156

end Borcea.HighDrift.Bank500
