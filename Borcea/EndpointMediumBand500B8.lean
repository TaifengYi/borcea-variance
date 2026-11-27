import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r180 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3673/5000) (by decide +kernel) (by decide +kernel)

theorem r184 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,54,(7853/10000),(113/200),-1⟩ (by decide +kernel)

theorem r185 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(3819/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r183 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r184 r185 (by decide +kernel) (by decide +kernel)

theorem r187 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,55,(1513/2000),(113/200),-1⟩ (by decide +kernel)

theorem r188 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,28,(3673/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r186 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r187 r188 (by decide +kernel) (by decide +kernel)

theorem r182 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (78907/100000) r183 r186 (by decide +kernel) (by decide +kernel)

theorem r189 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,127,(3673/5000),(719/1000),128⟩ (by decide +kernel)

theorem r181 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r182 r189 (by decide +kernel) (by decide +kernel)

theorem r179 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r180 r181 (by decide +kernel) (by decide +kernel)

theorem r192 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3641/5000) (by decide +kernel) (by decide +kernel)

theorem r194 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(3641/5000),(29/40),-1⟩ (by decide +kernel)

theorem r195 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(3641/5000),(837/1000),96⟩ (by decide +kernel)

theorem r193 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r194 r195 (by decide +kernel) (by decide +kernel)

theorem r191 : Receipt ⟨⟨(73063/100000),(78907/100000)⟩,⟨0,1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r192 r193 (by decide +kernel) (by decide +kernel)

theorem r197 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(1747/2500),(74/125),0⟩ (by decide +kernel)

theorem r199 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,28,(1747/2500),(29/40),-1⟩ (by decide +kernel)

theorem r200 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(1747/2500),(837/1000),96⟩ (by decide +kernel)

theorem r198 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r199 r200 (by decide +kernel) (by decide +kernel)

theorem r196 : Receipt ⟨⟨(78907/100000),(339/400)⟩,⟨0,1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r197 r198 (by decide +kernel) (by decide +kernel)

theorem r190 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (78907/100000) r191 r196 (by decide +kernel) (by decide +kernel)

theorem r178 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r179 r190 (by decide +kernel) (by decide +kernel)

theorem r203 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3673/5000) (by decide +kernel) (by decide +kernel)

theorem r205 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,55,(3673/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r206 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(3673/5000),(719/1000),192⟩ (by decide +kernel)

theorem r204 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r205 r206 (by decide +kernel) (by decide +kernel)

theorem r202 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r203 r204 (by decide +kernel) (by decide +kernel)

theorem r207 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(1747/2500),(837/1000),128⟩ (by decide +kernel)

theorem r201 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r202 r207 (by decide +kernel) (by decide +kernel)

theorem r177 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r178 r201 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
