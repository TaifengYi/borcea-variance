import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices07
import Borcea.EndpointHighNinetyBank.Part06

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r204 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .ratio (2/5) r205 r212

theorem r188 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (79/200) r189 r204

theorem r214 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,128,107,0,(949/1000),(79/400),(6/25),(77/250)⟩ 679320314765183 Borcea.HighDrift.Light.Ninety299.n214 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r215 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,54,0,(949/1000),(2057/10000),(6/25),(39/125)⟩ 39973936014093 Borcea.HighDrift.Light.Ninety299.n215 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r213 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (79/200) r214 r215

theorem r187 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 349 r188 r213

theorem r219 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,128,109,0,(949/1000),(2121/10000),(27/100),(171/500)⟩ 764849270270902 Borcea.HighDrift.Light.Ninety299.n219 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r220 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,55,0,(949/1000),(2131/10000),(27/100),(171/500)⟩ 44252490700816 Borcea.HighDrift.Light.Ninety299.n220 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r218 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 324 r219 r220

theorem r221 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,128,110,0,(949/1000),(2203/10000),(27/100),(173/500)⟩ 665924901679056 Borcea.HighDrift.Light.Ninety299.n221 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r217 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (17/40) r218 r221

theorem r222 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,55,0,(949/1000),(107/500),(27/100),(69/200)⟩ 36507436042170 Borcea.HighDrift.Light.Ninety299.n222 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r216 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 349 r217 r222

theorem r186 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (41/100) r187 r216

theorem r228 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ ⟨.split,128,107,0,(949/1000),(911/5000),(6/25),(321/1000)⟩ 752558408182734 Borcea.HighDrift.Light.Ninety299.n228 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r233 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,128,107,0,(179/200),(503/2500),(6/25),(309/1000)⟩ 1000985686258718 Borcea.HighDrift.Light.Ninety299.n233 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r234 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,128,107,0,(179/200),(2023/10000),(6/25),(77/250)⟩ 900636940749516 Borcea.HighDrift.Light.Ninety299.n234 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r232 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 312 r233 r234

theorem r235 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,128,107,0,(179/200),(2057/10000),(27/100),(337/1000)⟩ 917843251769212 Borcea.HighDrift.Light.Ninety299.n235 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r231 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .radius (31/80) r232 r235

theorem r236 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,128,107,0,(179/200),(2033/10000),(6/25),(309/1000)⟩ 826429921793479 Borcea.HighDrift.Light.Ninety299.n236 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r230 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 324 r231 r236

theorem r237 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,128,107,0,(949/1000),(911/5000),(6/25),(321/1000)⟩ 800007218285590 Borcea.HighDrift.Light.Ninety299.n237 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r229 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .ratio (2/5) r230 r237

theorem r227 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .angle (3/4) r228 r229

theorem r240 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,128,108,0,(179/200),(1051/5000),(27/100),(17/50)⟩ 879489061487092 Borcea.HighDrift.Light.Ninety299.n240 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r241 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,64,54,0,(179/200),(2123/10000),(27/100),(169/500)⟩ 49021227679211 Borcea.HighDrift.Light.Ninety299.n241 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r239 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 324 r240 r241

theorem r242 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,64,54,0,(949/1000),(119/625),(6/25),(13/40)⟩ 48011051465089 Borcea.HighDrift.Light.Ninety299.n242 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r238 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .ratio (2/5) r239 r242

theorem r226 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .radius (79/200) r227 r238

theorem r244 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,128,107,0,(949/1000),(93/500),(6/25),(159/500)⟩ 679320314765183 Borcea.HighDrift.Light.Ninety299.n244 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
