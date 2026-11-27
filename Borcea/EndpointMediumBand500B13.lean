import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r394 : Receipt ⟨⟨(263/200),(35797/25000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,98,(2617/5000),(2/5),0⟩ (by decide +kernel)

theorem r395 : Receipt ⟨⟨(263/200),(35797/25000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(2617/5000),(2/5),0⟩ (by decide +kernel)

theorem r393 : Receipt ⟨⟨(263/200),(35797/25000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r394 r395 (by decide +kernel) (by decide +kernel)

theorem r396 : Receipt ⟨⟨(263/200),(35797/25000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(5063/10000),(441/1000),0⟩ (by decide +kernel)

theorem r392 : Receipt ⟨⟨(263/200),(35797/25000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r393 r396 (by decide +kernel) (by decide +kernel)

theorem r399 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(4743/10000),(201/500),0⟩ (by decide +kernel)

theorem r400 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,23,(4743/10000),(201/500),0⟩ (by decide +kernel)

theorem r398 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r399 r400 (by decide +kernel) (by decide +kernel)

theorem r401 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(4743/10000),(441/1000),0⟩ (by decide +kernel)

theorem r397 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/16) r398 r401 (by decide +kernel) (by decide +kernel)

theorem r391 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (35797/25000) r392 r397 (by decide +kernel) (by decide +kernel)

theorem r402 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(2241/5000),(513/1000),0⟩ (by decide +kernel)

theorem r390 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r391 r402 (by decide +kernel) (by decide +kernel)

theorem r403 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,50,(2241/5000),(513/1000),0⟩ (by decide +kernel)

theorem r389 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r390 r403 (by decide +kernel) (by decide +kernel)

theorem r407 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,97,(841/2000),(201/500),0⟩ (by decide +kernel)

theorem r408 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,26,(841/2000),(441/1000),0⟩ (by decide +kernel)

theorem r406 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/16) r407 r408 (by decide +kernel) (by decide +kernel)

theorem r409 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,13,(1987/5000),(513/1000),0⟩ (by decide +kernel)

theorem r405 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r406 r409 (by decide +kernel) (by decide +kernel)

theorem r410 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,26,(1987/5000),(513/1000),0⟩ (by decide +kernel)

theorem r404 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r405 r410 (by decide +kernel) (by decide +kernel)

theorem r388 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1239/800) r389 r404 (by decide +kernel) (by decide +kernel)

theorem r413 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,56,(2241/5000),(74/125),0⟩ (by decide +kernel)

theorem r414 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,14,(2241/5000),(74/125),0⟩ (by decide +kernel)

theorem r412 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r413 r414 (by decide +kernel) (by decide +kernel)

theorem r415 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(1987/5000),(74/125),0⟩ (by decide +kernel)

theorem r411 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1239/800) r412 r415 (by decide +kernel) (by decide +kernel)

theorem r387 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/8) r388 r411 (by decide +kernel) (by decide +kernel)

theorem r418 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,55,(323/1000),(513/1000),0⟩ (by decide +kernel)

theorem r419 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,14,(323/1000),(513/1000),0⟩ (by decide +kernel)

theorem r417 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r418 r419 (by decide +kernel) (by decide +kernel)

theorem r420 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(323/1000),(74/125),0⟩ (by decide +kernel)

theorem r416 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/8) r417 r420 (by decide +kernel) (by decide +kernel)

theorem r386 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r387 r416 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
