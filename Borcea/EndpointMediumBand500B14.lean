import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r425 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,30,(2241/5000),(29/40),-1⟩ (by decide +kernel)

theorem r426 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(2241/5000),(29/40),-1⟩ (by decide +kernel)

theorem r424 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r425 r426 (by decide +kernel) (by decide +kernel)

theorem r427 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,30,(1987/5000),(29/40),-1⟩ (by decide +kernel)

theorem r423 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1239/800) r424 r427 (by decide +kernel) (by decide +kernel)

theorem r430 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(713/2000),(331/500),0⟩ (by decide +kernel)

theorem r431 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(713/2000),(29/40),-1⟩ (by decide +kernel)

theorem r429 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r430 r431 (by decide +kernel) (by decide +kernel)

theorem r432 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(29/40),-1⟩ (by decide +kernel)

theorem r428 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1613/800) r429 r432 (by decide +kernel) (by decide +kernel)

theorem r422 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r423 r428 (by decide +kernel) (by decide +kernel)

theorem r435 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,30,(1987/5000),(783/1000),-1⟩ (by decide +kernel)

theorem r436 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(783/1000),-1⟩ (by decide +kernel)

theorem r434 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r435 r436 (by decide +kernel) (by decide +kernel)

theorem r439 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(1987/5000),(811/1000),-1⟩ (by decide +kernel)

theorem r440 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(811/1000),-1⟩ (by decide +kernel)

theorem r438 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r439 r440 (by decide +kernel) (by decide +kernel)

theorem r442 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,124,(323/1000),(103/125),-1⟩ (by decide +kernel)

theorem r445 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(1987/5000),(831/1000),-1⟩ (by decide +kernel)

theorem r446 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(323/1000),(831/1000),512⟩ (by decide +kernel)

theorem r444 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r445 r446 (by decide +kernel) (by decide +kernel)

theorem r449 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,125,(1987/5000),(417/500),256⟩ (by decide +kernel)

theorem r450 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(323/1000),(417/500),256⟩ (by decide +kernel)

theorem r448 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r449 r450 (by decide +kernel) (by decide +kernel)

theorem r452 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(99219/100000),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,125,(1987/5000),(837/1000),256⟩ (by decide +kernel)

theorem r453 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(99219/100000),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(323/1000),(837/1000),256⟩ (by decide +kernel)

theorem r451 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(99219/100000),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r452 r453 (by decide +kernel) (by decide +kernel)

theorem r447 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(49219/50000),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (99219/100000) r448 r451 (by decide +kernel) (by decide +kernel)

theorem r443 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(31/32),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (49219/50000) r444 r447 (by decide +kernel) (by decide +kernel)

theorem r441 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (31/32) r442 r443 (by decide +kernel) (by decide +kernel)

theorem r437 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) r438 r441 (by decide +kernel) (by decide +kernel)

theorem r433 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r434 r437 (by decide +kernel) (by decide +kernel)

theorem r421 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r422 r433 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
