import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r301 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1987/5000) (by decide +kernel) (by decide +kernel)

theorem r304 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2241/5000) (by decide +kernel) (by decide +kernel)

theorem r307 : Receipt ⟨⟨(263/200),(35797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (5063/10000) (by decide +kernel) (by decide +kernel)

theorem r309 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4743/10000) (by decide +kernel) (by decide +kernel)

theorem r312 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,40,(4903/10000),(163/500),0⟩ (by decide +kernel)

theorem r313 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,20,(4743/10000),(9/25),0⟩ (by decide +kernel)

theorem r311 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r312 r313 (by decide +kernel) (by decide +kernel)

theorem r314 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,20,(4743/10000),(9/25),0⟩ (by decide +kernel)

theorem r310 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r311 r314 (by decide +kernel) (by decide +kernel)

theorem r308 : Receipt ⟨⟨(35797/25000),(1239/800)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/32) r309 r310 (by decide +kernel) (by decide +kernel)

theorem r306 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (35797/25000) r307 r308 (by decide +kernel) (by decide +kernel)

theorem r315 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,39,(2241/5000),(419/1000),0⟩ (by decide +kernel)

theorem r305 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r306 r315 (by decide +kernel) (by decide +kernel)

theorem r303 : Receipt ⟨⟨(263/200),(1239/800)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/16) r304 r305 (by decide +kernel) (by decide +kernel)

theorem r320 : Receipt ⟨⟨(1239/800),(166563/100000)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4459/10000) (by decide +kernel) (by decide +kernel)

theorem r322 : Receipt ⟨⟨(1239/800),(166563/100000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,83,(4609/10000),(163/500),0⟩ (by decide +kernel)

theorem r323 : Receipt ⟨⟨(1239/800),(166563/100000)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,21,(4459/10000),(9/25),0⟩ (by decide +kernel)

theorem r321 : Receipt ⟨⟨(1239/800),(166563/100000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r322 r323 (by decide +kernel) (by decide +kernel)

theorem r319 : Receipt ⟨⟨(1239/800),(166563/100000)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/16) r320 r321 (by decide +kernel) (by decide +kernel)

theorem r326 : Receipt ⟨⟨(166563/100000),(713/400)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (869/2000) (by decide +kernel) (by decide +kernel)

theorem r328 : Receipt ⟨⟨(166563/100000),(713/400)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,87,(869/2000),(163/500),0⟩ (by decide +kernel)

theorem r329 : Receipt ⟨⟨(166563/100000),(713/400)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,22,(869/2000),(163/500),0⟩ (by decide +kernel)

theorem r327 : Receipt ⟨⟨(166563/100000),(713/400)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r328 r329 (by decide +kernel) (by decide +kernel)

theorem r325 : Receipt ⟨⟨(166563/100000),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/16) r326 r327 (by decide +kernel) (by decide +kernel)

theorem r330 : Receipt ⟨⟨(166563/100000),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,22,(841/2000),(9/25),0⟩ (by decide +kernel)

theorem r324 : Receipt ⟨⟨(166563/100000),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r325 r330 (by decide +kernel) (by decide +kernel)

theorem r318 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (166563/100000) r319 r324 (by decide +kernel) (by decide +kernel)

theorem r331 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,43,(841/2000),(9/25),0⟩ (by decide +kernel)

theorem r317 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r318 r331 (by decide +kernel) (by decide +kernel)

theorem r332 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,43,(1987/5000),(419/1000),0⟩ (by decide +kernel)

theorem r316 : Receipt ⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r317 r332 (by decide +kernel) (by decide +kernel)

theorem r302 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1239/800) r303 r316 (by decide +kernel) (by decide +kernel)

theorem r300 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/8) r301 r302 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
