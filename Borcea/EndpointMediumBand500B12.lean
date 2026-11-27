import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r335 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (713/2000) (by decide +kernel) (by decide +kernel)

theorem r337 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨0,(1/16)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (323/1000) (by decide +kernel) (by decide +kernel)

theorem r339 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/16),(3/32)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (323/1000) (by decide +kernel) (by decide +kernel)

theorem r342 : Receipt ⟨⟨(1613/800),(6666/3125)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (224/625) (by decide +kernel) (by decide +kernel)

theorem r344 : Receipt ⟨⟨(6666/3125),(9/4)⟩,⟨(3/32),(5469/50000)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (683/2000) (by decide +kernel) (by decide +kernel)

theorem r346 : Receipt ⟨⟨(6666/3125),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,29,(683/2000),(51/200),0⟩ (by decide +kernel)

theorem r347 : Receipt ⟨⟨(6666/3125),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,7,(683/2000),(51/200),0⟩ (by decide +kernel)

theorem r345 : Receipt ⟨⟨(6666/3125),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r346 r347 (by decide +kernel) (by decide +kernel)

theorem r343 : Receipt ⟨⟨(6666/3125),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5469/50000) r344 r345 (by decide +kernel) (by decide +kernel)

theorem r341 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (6666/3125) r342 r343 (by decide +kernel) (by decide +kernel)

theorem r348 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,8,(323/1000),(37/125),0⟩ (by decide +kernel)

theorem r340 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r341 r348 (by decide +kernel) (by decide +kernel)

theorem r338 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/16),(1/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/32) r339 r340 (by decide +kernel) (by decide +kernel)

theorem r336 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/16) r337 r338 (by decide +kernel) (by decide +kernel)

theorem r334 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1613/800) r335 r336 (by decide +kernel) (by decide +kernel)

theorem r355 : Receipt ⟨⟨(713/400),(94969/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (497/1250) (by decide +kernel) (by decide +kernel)

theorem r357 : Receipt ⟨⟨(713/400),(94969/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,74,(1027/2500),(283/1000),0⟩ (by decide +kernel)

theorem r358 : Receipt ⟨⟨(713/400),(94969/50000)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,19,(497/1250),(39/125),0⟩ (by decide +kernel)

theorem r356 : Receipt ⟨⟨(713/400),(94969/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r357 r358 (by decide +kernel) (by decide +kernel)

theorem r354 : Receipt ⟨⟨(713/400),(94969/50000)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/32) r355 r356 (by decide +kernel) (by decide +kernel)

theorem r360 : Receipt ⟨⟨(94969/50000),(1613/800)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,78,(1947/5000),(283/1000),0⟩ (by decide +kernel)

theorem r361 : Receipt ⟨⟨(94969/50000),(1613/800)⟩,⟨(1/8),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,20,(377/1000),(39/125),0⟩ (by decide +kernel)

theorem r359 : Receipt ⟨⟨(94969/50000),(1613/800)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r360 r361 (by decide +kernel) (by decide +kernel)

theorem r353 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (94969/50000) r354 r359 (by decide +kernel) (by decide +kernel)

theorem r362 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,20,(713/2000),(363/1000),0⟩ (by decide +kernel)

theorem r352 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r353 r362 (by decide +kernel) (by decide +kernel)

theorem r368 : Receipt ⟨⟨(1613/800),(6666/3125)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,35,(3701/10000),(129/500),0⟩ (by decide +kernel)

theorem r369 : Receipt ⟨⟨(6666/3125),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,37,(1763/5000),(129/500),0⟩ (by decide +kernel)

theorem r367 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (6666/3125) r368 r369 (by decide +kernel) (by decide +kernel)

theorem r370 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,19,(683/2000),(57/200),0⟩ (by decide +kernel)

theorem r366 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r367 r370 (by decide +kernel) (by decide +kernel)

theorem r371 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,37,(683/2000),(57/200),0⟩ (by decide +kernel)

theorem r365 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r366 r371 (by decide +kernel) (by decide +kernel)

theorem r372 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,43,(683/2000),(39/125),0⟩ (by decide +kernel)

theorem r364 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/32) r365 r372 (by decide +kernel) (by decide +kernel)

theorem r373 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,11,(323/1000),(363/1000),0⟩ (by decide +kernel)

theorem r363 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r364 r373 (by decide +kernel) (by decide +kernel)

theorem r351 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1613/800) r352 r363 (by decide +kernel) (by decide +kernel)

theorem r375 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,78,(713/2000),(363/1000),0⟩ (by decide +kernel)

theorem r376 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,21,(323/1000),(363/1000),0⟩ (by decide +kernel)

theorem r374 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1613/800) r375 r376 (by decide +kernel) (by decide +kernel)

theorem r350 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r351 r374 (by decide +kernel) (by decide +kernel)

theorem r381 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(377/1000),(9/25),0⟩ (by decide +kernel)

theorem r382 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,23,(377/1000),(9/25),0⟩ (by decide +kernel)

theorem r380 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r381 r382 (by decide +kernel) (by decide +kernel)

theorem r383 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(713/2000),(419/1000),0⟩ (by decide +kernel)

theorem r379 : Receipt ⟨⟨(713/400),(1613/800)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r380 r383 (by decide +kernel) (by decide +kernel)

theorem r384 : Receipt ⟨⟨(1613/800),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(323/1000),(419/1000),0⟩ (by decide +kernel)

theorem r378 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (1613/800) r379 r384 (by decide +kernel) (by decide +kernel)

theorem r385 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(323/1000),(419/1000),0⟩ (by decide +kernel)

theorem r377 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r378 r385 (by decide +kernel) (by decide +kernel)

theorem r349 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/16) r350 r377 (by decide +kernel) (by decide +kernel)

theorem r333 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/8) r334 r349 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
