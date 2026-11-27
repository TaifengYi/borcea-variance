import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band1000

theorem r49 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2973/5000) (by decide +kernel) (by decide +kernel)

theorem r52 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(679/1000),(509/1000),0⟩ (by decide +kernel)

theorem r53 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,26,(3141/5000),(509/1000),0⟩ (by decide +kernel)

theorem r51 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (48219/50000) r52 r53 (by decide +kernel) (by decide +kernel)

theorem r54 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,13,(2973/5000),(74/125),0⟩ (by decide +kernel)

theorem r50 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r51 r54 (by decide +kernel) (by decide +kernel)

theorem r48 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r49 r50 (by decide +kernel) (by decide +kernel)

theorem r56 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1281/2500) (by decide +kernel) (by decide +kernel)

theorem r59 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(5827/10000),(509/1000),0⟩ (by decide +kernel)

theorem r60 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,54,(2711/5000),(509/1000),0⟩ (by decide +kernel)

theorem r58 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (119813/100000) r59 r60 (by decide +kernel) (by decide +kernel)

theorem r61 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,14,(1281/2500),(74/125),0⟩ (by decide +kernel)

theorem r57 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r58 r61 (by decide +kernel) (by decide +kernel)

theorem r55 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r56 r57 (by decide +kernel) (by decide +kernel)

theorem r47 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (173/160) r48 r55 (by decide +kernel) (by decide +kernel)

theorem r65 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,57,(2973/5000),(29/40),-1⟩ (by decide +kernel)

theorem r66 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1500,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(2973/5000),(29/40),-1⟩ (by decide +kernel)

theorem r64 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 1500 r65 r66 (by decide +kernel) (by decide +kernel)

theorem r67 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(1281/2500),(29/40),-1⟩ (by decide +kernel)

theorem r63 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (173/160) r64 r67 (by decide +kernel) (by decide +kernel)

theorem r70 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(6439/10000),(837/1000),256⟩ (by decide +kernel)

theorem r71 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(2973/5000),(837/1000),256⟩ (by decide +kernel)

theorem r69 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (48219/50000) r70 r71 (by decide +kernel) (by decide +kernel)

theorem r73 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(1281/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r74 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(1281/2500),(837/1000),256⟩ (by decide +kernel)

theorem r72 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r73 r74 (by decide +kernel) (by decide +kernel)

theorem r68 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (173/160) r69 r72 (by decide +kernel) (by decide +kernel)

theorem r62 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r63 r68 (by decide +kernel) (by decide +kernel)

theorem r46 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r47 r62 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band1000
