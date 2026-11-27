import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r210 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1281/2500) (by decide +kernel) (by decide +kernel)

theorem r214 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (6439/10000) (by decide +kernel) (by decide +kernel)

theorem r217 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (679/1000) (by decide +kernel) (by decide +kernel)

theorem r220 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,50,(7007/10000),(461/1000),0⟩ (by decide +kernel)

theorem r221 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,50,(679/1000),(509/1000),0⟩ (by decide +kernel)

theorem r219 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r220 r221 (by decide +kernel) (by decide +kernel)

theorem r222 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(679/1000),(509/1000),0⟩ (by decide +kernel)

theorem r218 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r219 r222 (by decide +kernel) (by decide +kernel)

theorem r216 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/16) r217 r218 (by decide +kernel) (by decide +kernel)

theorem r223 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,49,(6439/10000),(74/125),0⟩ (by decide +kernel)

theorem r215 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r216 r223 (by decide +kernel) (by decide +kernel)

theorem r213 : Receipt ⟨⟨(339/400),(48219/50000)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/8) r214 r215 (by decide +kernel) (by decide +kernel)

theorem r226 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3141/5000) (by decide +kernel) (by decide +kernel)

theorem r229 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,103,(649/1000),(461/1000),0⟩ (by decide +kernel)

theorem r230 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,51,(3141/5000),(509/1000),0⟩ (by decide +kernel)

theorem r228 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r229 r230 (by decide +kernel) (by decide +kernel)

theorem r231 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,26,(3141/5000),(509/1000),0⟩ (by decide +kernel)

theorem r227 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r228 r231 (by decide +kernel) (by decide +kernel)

theorem r225 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/8) r226 r227 (by decide +kernel) (by decide +kernel)

theorem r232 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,51,(2973/5000),(74/125),0⟩ (by decide +kernel)

theorem r224 : Receipt ⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r225 r232 (by decide +kernel) (by decide +kernel)

theorem r212 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (48219/50000) r213 r224 (by decide +kernel) (by decide +kernel)

theorem r238 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (5827/10000) (by decide +kernel) (by decide +kernel)

theorem r240 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,45,(6023/10000),(2/5),0⟩ (by decide +kernel)

theorem r241 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,23,(5827/10000),(441/1000),0⟩ (by decide +kernel)

theorem r239 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r240 r241 (by decide +kernel) (by decide +kernel)

theorem r237 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/16) r238 r239 (by decide +kernel) (by decide +kernel)

theorem r243 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(1121/2000),(2/5),0⟩ (by decide +kernel)

theorem r244 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,24,(2711/5000),(441/1000),0⟩ (by decide +kernel)

theorem r242 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r243 r244 (by decide +kernel) (by decide +kernel)

theorem r236 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (119813/100000) r237 r242 (by decide +kernel) (by decide +kernel)

theorem r246 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,23,(5827/10000),(441/1000),0⟩ (by decide +kernel)

theorem r247 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,24,(2711/5000),(441/1000),0⟩ (by decide +kernel)

theorem r245 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (119813/100000) r246 r247 (by decide +kernel) (by decide +kernel)

theorem r235 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r236 r245 (by decide +kernel) (by decide +kernel)

theorem r249 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,23,(551/1000),(513/1000),0⟩ (by decide +kernel)

theorem r250 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,24,(1281/2500),(513/1000),0⟩ (by decide +kernel)

theorem r248 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (119813/100000) r249 r250 (by decide +kernel) (by decide +kernel)

theorem r234 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r235 r248 (by decide +kernel) (by decide +kernel)

theorem r255 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,105,(6023/10000),(461/1000),0⟩ (by decide +kernel)

theorem r256 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(5827/10000),(509/1000),0⟩ (by decide +kernel)

theorem r254 : Receipt ⟨⟨(173/160),(119813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r255 r256 (by decide +kernel) (by decide +kernel)

theorem r257 : Receipt ⟨⟨(119813/100000),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,108,(2711/5000),(509/1000),0⟩ (by decide +kernel)

theorem r253 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (119813/100000) r254 r257 (by decide +kernel) (by decide +kernel)

theorem r258 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(1281/2500),(74/125),0⟩ (by decide +kernel)

theorem r252 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r253 r258 (by decide +kernel) (by decide +kernel)

theorem r259 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,54,(1281/2500),(74/125),0⟩ (by decide +kernel)

theorem r251 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r252 r259 (by decide +kernel) (by decide +kernel)

theorem r233 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/8) r234 r251 (by decide +kernel) (by decide +kernel)

theorem r211 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (173/160) r212 r233 (by decide +kernel) (by decide +kernel)

theorem r209 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r210 r211 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
