import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r147 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3793/5000) (by decide +kernel) (by decide +kernel)

theorem r151 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3967/5000) (by decide +kernel) (by decide +kernel)

theorem r155 : Receipt ⟨⟨(491/800),(67219/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,52,(8427/10000),(113/200),-1⟩ (by decide +kernel)

theorem r156 : Receipt ⟨⟨(491/800),(67219/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,26,(823/1000),(623/1000),-1⟩ (by decide +kernel)

theorem r154 : Receipt ⟨⟨(491/800),(67219/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r155 r156 (by decide +kernel) (by decide +kernel)

theorem r158 : Receipt ⟨⟨(67219/100000),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,53,(4071/5000),(113/200),-1⟩ (by decide +kernel)

theorem r159 : Receipt ⟨⟨(67219/100000),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(3967/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r157 : Receipt ⟨⟨(67219/100000),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r158 r159 (by decide +kernel) (by decide +kernel)

theorem r153 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (67219/100000) r154 r157 (by decide +kernel) (by decide +kernel)

theorem r160 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,53,(3967/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r152 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r153 r160 (by decide +kernel) (by decide +kernel)

theorem r150 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r151 r152 (by decide +kernel) (by decide +kernel)

theorem r163 : Receipt ⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,26,(7897/10000),(29/40),-1⟩ (by decide +kernel)

theorem r164 : Receipt ⟨⟨(67219/100000),(73063/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(3793/5000),(29/40),-1⟩ (by decide +kernel)

theorem r162 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (67219/100000) r163 r164 (by decide +kernel) (by decide +kernel)

theorem r165 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(3793/5000),(29/40),-1⟩ (by decide +kernel)

theorem r161 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r162 r165 (by decide +kernel) (by decide +kernel)

theorem r149 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r150 r161 (by decide +kernel) (by decide +kernel)

theorem r170 : Receipt ⟨⟨(491/800),(67219/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(823/1000),(719/1000),96⟩ (by decide +kernel)

theorem r171 : Receipt ⟨⟨(491/800),(67219/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(823/1000),(719/1000),128⟩ (by decide +kernel)

theorem r169 : Receipt ⟨⟨(491/800),(67219/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r170 r171 (by decide +kernel) (by decide +kernel)

theorem r172 : Receipt ⟨⟨(67219/100000),(73063/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(3967/5000),(719/1000),96⟩ (by decide +kernel)

theorem r168 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (67219/100000) r169 r172 (by decide +kernel) (by decide +kernel)

theorem r173 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(3967/5000),(719/1000),128⟩ (by decide +kernel)

theorem r167 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r168 r173 (by decide +kernel) (by decide +kernel)

theorem r175 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(3793/5000),(837/1000),64⟩ (by decide +kernel)

theorem r176 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(3793/5000),(837/1000),128⟩ (by decide +kernel)

theorem r174 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r175 r176 (by decide +kernel) (by decide +kernel)

theorem r166 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r167 r174 (by decide +kernel) (by decide +kernel)

theorem r148 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r149 r166 (by decide +kernel) (by decide +kernel)

theorem r146 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r147 r148 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
