import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices08
import Borcea.EndpointHighNinetyBank.Part07

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r245 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,64,54,0,(949/1000),(1943/10000),(6/25),(161/500)⟩ 39973936014093 Borcea.HighDrift.Light.Ninety299.n245 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r243 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .radius (79/200) r244 r245

theorem r225 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 349 r226 r243

theorem r249 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,128,109,0,(949/1000),(1987/10000),(6/25),(329/1000)⟩ 764849270270902 Borcea.HighDrift.Light.Ninety299.n249 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r250 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,64,55,0,(949/1000),(251/1250),(6/25),(327/1000)⟩ 44252490700816 Borcea.HighDrift.Light.Ninety299.n250 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r248 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 324 r249 r250

theorem r251 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,128,110,0,(949/1000),(2069/10000),(27/100),(357/1000)⟩ 665924901679056 Borcea.HighDrift.Light.Ninety299.n251 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r247 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .radius (17/40) r248 r251

theorem r252 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,64,55,0,(949/1000),(81/400),(6/25),(33/100)⟩ 36507436042170 Borcea.HighDrift.Light.Ninety299.n252 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r246 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 349 r247 r252

theorem r224 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .radius (41/100) r225 r246

theorem r258 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,8,16⟩ ⟨.split,128,107,0,(949/1000),(777/5000),(21/100),(159/500)⟩ 752558408182734 Borcea.HighDrift.Light.Ninety299.n258 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r263 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,128,107,0,(179/200),(109/625),(6/25),(83/250)⟩ 1000985686258718 Borcea.HighDrift.Light.Ninety299.n263 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r264 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,128,107,0,(179/200),(1767/10000),(6/25),(33/100)⟩ 900636940749516 Borcea.HighDrift.Light.Ninety299.n264 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r262 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .degree 312 r263 r264

theorem r265 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,128,107,0,(179/200),(1789/10000),(6/25),(167/500)⟩ 917843251769212 Borcea.HighDrift.Light.Ninety299.n265 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r261 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .radius (31/80) r262 r265

theorem r266 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,128,107,0,(949/1000),(777/5000),(21/100),(159/500)⟩ 800007218285590 Borcea.HighDrift.Light.Ninety299.n266 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r260 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .ratio (2/5) r261 r266

theorem r267 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,128,107,0,(949/1000),(399/2500),(21/100),(63/200)⟩ 826429921793479 Borcea.HighDrift.Light.Ninety299.n267 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r259 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .degree 324 r260 r267

theorem r257 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .angle (3/4) r258 r259

theorem r270 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,128,108,0,(179/200),(917/5000),(6/25),(337/1000)⟩ 879489061487092 Borcea.HighDrift.Light.Ninety299.n270 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r271 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,64,54,0,(179/200),(469/2500),(6/25),(333/1000)⟩ 49021227679211 Borcea.HighDrift.Light.Ninety299.n271 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r269 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .degree 324 r270 r271

theorem r272 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,64,54,0,(949/1000),(1637/10000),(21/100),(161/500)⟩ 48011051465089 Borcea.HighDrift.Light.Ninety299.n272 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r268 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .ratio (2/5) r269 r272

theorem r256 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .radius (79/200) r257 r268

theorem r278 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ ⟨.split,64,54,0,(179/200),(1209/10000),(9/50),(41/125)⟩ 53751438937481 Borcea.HighDrift.Light.Ninety299.n278 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r282 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(867/1000),(163/1250),(9/50),(161/500)⟩ 993745674983998 Borcea.HighDrift.Light.Ninety299.n282 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
