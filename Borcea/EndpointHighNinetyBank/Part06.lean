import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices06
import Borcea.EndpointHighNinetyBank.Part05

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r179 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (2/5) r180 r181

theorem r177 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .angle (3/4) r178 r179

theorem r182 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,55,0,(949/1000),(2193/10000),(27/100),(42/125)⟩ 44252490700816 Borcea.HighDrift.Light.Ninety299.n182 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r176 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 324 r177 r182

theorem r183 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,110,0,(949/1000),(227/1000),(27/100),(341/1000)⟩ 665924901679056 Borcea.HighDrift.Light.Ninety299.n183 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r175 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (17/40) r176 r183

theorem r184 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,55,0,(949/1000),(2197/10000),(27/100),(17/50)⟩ 36507436042170 Borcea.HighDrift.Light.Ninety299.n184 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r174 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 349 r175 r184

theorem r124 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (41/100) r125 r174

theorem r190 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ ⟨.split,128,107,0,(949/1000),(489/2500),(6/25),(31/100)⟩ 752558408182734 Borcea.HighDrift.Light.Ninety299.n190 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r196 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,128,107,0,(867/1000),(2241/10000),(27/100),(319/1000)⟩ 993745674983998 Borcea.HighDrift.Light.Ninety299.n196 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r197 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,128,107,0,(179/200),(1073/5000),(27/100),(323/1000)⟩ 890277243100110 Borcea.HighDrift.Light.Ninety299.n197 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r195 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .ratio (3/8) r196 r197

theorem r198 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,128,107,0,(179/200),(2151/10000),(27/100),(323/1000)⟩ 900636940749516 Borcea.HighDrift.Light.Ninety299.n198 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r194 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 312 r195 r198

theorem r199 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,128,107,0,(179/200),(2191/10000),(27/100),(13/40)⟩ 917843251769212 Borcea.HighDrift.Light.Ninety299.n199 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r193 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (31/80) r194 r199

theorem r200 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,128,107,0,(179/200),(539/2500),(27/100),(81/250)⟩ 826429921793479 Borcea.HighDrift.Light.Ninety299.n200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r192 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 324 r193 r200

theorem r202 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,128,107,0,(949/1000),(489/2500),(6/25),(31/100)⟩ 800007218285590 Borcea.HighDrift.Light.Ninety299.n202 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r203 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,64,54,0,(949/1000),(983/5000),(6/25),(309/1000)⟩ 46452782821802 Borcea.HighDrift.Light.Ninety299.n203 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r201 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 324 r202 r203

theorem r191 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .ratio (2/5) r192 r201

theorem r189 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .angle (3/4) r190 r191

theorem r207 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ ⟨.split,32,27,0,(179/200),(559/2500),(27/100),(41/125)⟩ 3368845643489 Borcea.HighDrift.Light.Ninety299.n207 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r209 : Receipt ⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,128,108,0,(179/200),(559/2500),(27/100),(163/500)⟩ 870100112432276 Borcea.HighDrift.Light.Ninety299.n209 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r210 : Receipt ⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ ⟨.split,64,54,0,(179/200),(2281/10000),(27/100),(41/125)⟩ 54888405186024 Borcea.HighDrift.Light.Ninety299.n210 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r208 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (161/400) r209 r210

theorem r206 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .angle (3/4) r207 r208

theorem r211 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,54,0,(179/200),(1123/5000),(27/100),(327/1000)⟩ 49021227679211 Borcea.HighDrift.Light.Ninety299.n211 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r205 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 324 r206 r211

theorem r212 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,128,108,0,(949/1000),(1019/5000),(6/25),(157/500)⟩ 689501672351646 Borcea.HighDrift.Light.Ninety299.n212 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
