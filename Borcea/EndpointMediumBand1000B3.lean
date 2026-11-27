import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band1000

theorem r80 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,111,(4743/10000),(509/1000),0⟩ (by decide +kernel)

theorem r81 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1500,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,28,(4743/10000),(509/1000),0⟩ (by decide +kernel)

theorem r79 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 1500 r80 r81 (by decide +kernel) (by decide +kernel)

theorem r82 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,28,(2241/5000),(74/125),0⟩ (by decide +kernel)

theorem r78 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r79 r82 (by decide +kernel) (by decide +kernel)

theorem r85 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨0,(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,43,(841/2000),(9/25),0⟩ (by decide +kernel)

theorem r86 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨0,(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,11,(1987/5000),(419/1000),0⟩ (by decide +kernel)

theorem r84 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r85 r86 (by decide +kernel) (by decide +kernel)

theorem r87 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(1987/5000),(74/125),0⟩ (by decide +kernel)

theorem r83 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r84 r87 (by decide +kernel) (by decide +kernel)

theorem r77 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1239/800) r78 r83 (by decide +kernel) (by decide +kernel)

theorem r91 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (713/2000) (by decide +kernel) (by decide +kernel)

theorem r93 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(377/1000),(9/25),0⟩ (by decide +kernel)

theorem r94 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/8),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(713/2000),(419/1000),0⟩ (by decide +kernel)

theorem r92 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r93 r94 (by decide +kernel) (by decide +kernel)

theorem r90 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/8) r91 r92 (by decide +kernel) (by decide +kernel)

theorem r96 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,48,(683/2000),(9/25),0⟩ (by decide +kernel)

theorem r97 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨0,(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(323/1000),(419/1000),0⟩ (by decide +kernel)

theorem r95 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r96 r97 (by decide +kernel) (by decide +kernel)

theorem r89 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1613/800) r90 r95 (by decide +kernel) (by decide +kernel)

theorem r98 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(323/1000),(74/125),0⟩ (by decide +kernel)

theorem r88 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r89 r98 (by decide +kernel) (by decide +kernel)

theorem r76 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r77 r88 (by decide +kernel) (by decide +kernel)

theorem r101 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(1987/5000),(29/40),-1⟩ (by decide +kernel)

theorem r102 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(29/40),-1⟩ (by decide +kernel)

theorem r100 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r101 r102 (by decide +kernel) (by decide +kernel)

theorem r104 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(783/1000),-1⟩ (by decide +kernel)

theorem r106 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(811/1000),-1⟩ (by decide +kernel)

theorem r108 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(103/125),-1⟩ (by decide +kernel)

theorem r109 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(31/32),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,126,(323/1000),(837/1000),512⟩ (by decide +kernel)

theorem r107 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (31/32) r108 r109 (by decide +kernel) (by decide +kernel)

theorem r105 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) r106 r107 (by decide +kernel) (by decide +kernel)

theorem r103 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r104 r105 (by decide +kernel) (by decide +kernel)

theorem r99 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r100 r103 (by decide +kernel) (by decide +kernel)

theorem r75 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r76 r99 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band1000
