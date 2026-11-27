import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r267 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,111,(679/1000),(569/1000),-1⟩ (by decide +kernel)

theorem r268 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,56,(679/1000),(569/1000),-1⟩ (by decide +kernel)

theorem r266 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r267 r268 (by decide +kernel) (by decide +kernel)

theorem r269 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,56,(679/1000),(623/1000),-1⟩ (by decide +kernel)

theorem r265 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r266 r269 (by decide +kernel) (by decide +kernel)

theorem r270 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,28,(6439/10000),(29/40),-1⟩ (by decide +kernel)

theorem r264 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r265 r270 (by decide +kernel) (by decide +kernel)

theorem r273 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,57,(649/1000),(113/200),-1⟩ (by decide +kernel)

theorem r274 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(3141/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r272 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r273 r274 (by decide +kernel) (by decide +kernel)

theorem r275 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(2973/5000),(29/40),-1⟩ (by decide +kernel)

theorem r271 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r272 r275 (by decide +kernel) (by decide +kernel)

theorem r263 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (48219/50000) r264 r271 (by decide +kernel) (by decide +kernel)

theorem r277 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,113,(3141/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r278 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(2973/5000),(29/40),-1⟩ (by decide +kernel)

theorem r276 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r277 r278 (by decide +kernel) (by decide +kernel)

theorem r262 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r263 r276 (by decide +kernel) (by decide +kernel)

theorem r282 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,58,(5827/10000),(623/1000),-1⟩ (by decide +kernel)

theorem r283 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(2711/5000),(623/1000),-1⟩ (by decide +kernel)

theorem r281 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (119813/100000) r282 r283 (by decide +kernel) (by decide +kernel)

theorem r284 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(1281/2500),(29/40),-1⟩ (by decide +kernel)

theorem r280 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r281 r284 (by decide +kernel) (by decide +kernel)

theorem r285 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(1281/2500),(29/40),-1⟩ (by decide +kernel)

theorem r279 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r280 r285 (by decide +kernel) (by decide +kernel)

theorem r261 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (173/160) r262 r279 (by decide +kernel) (by decide +kernel)

theorem r289 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,126,(679/1000),(719/1000),128⟩ (by decide +kernel)

theorem r290 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(6439/10000),(837/1000),128⟩ (by decide +kernel)

theorem r288 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r289 r290 (by decide +kernel) (by decide +kernel)

theorem r292 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,57,(2973/5000),(783/1000),-1⟩ (by decide +kernel)

theorem r293 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,123,(2973/5000),(837/1000),192⟩ (by decide +kernel)

theorem r291 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r292 r293 (by decide +kernel) (by decide +kernel)

theorem r287 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (48219/50000) r288 r291 (by decide +kernel) (by decide +kernel)

theorem r295 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(1281/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r296 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,124,(1281/2500),(837/1000),192⟩ (by decide +kernel)

theorem r294 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r295 r296 (by decide +kernel) (by decide +kernel)

theorem r286 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (173/160) r287 r294 (by decide +kernel) (by decide +kernel)

theorem r260 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r261 r286 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
