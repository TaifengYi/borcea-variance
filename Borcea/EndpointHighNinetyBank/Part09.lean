import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices09
import Borcea.EndpointHighNinetyBank.Part08

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r283 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(179/200),(1209/10000),(9/50),(327/1000)⟩ 890277243100110 Borcea.HighDrift.Light.Ninety299.n283 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r281 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .ratio (3/8) r282 r283

theorem r284 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(179/200),(627/5000),(9/50),(323/1000)⟩ 900636940749516 Borcea.HighDrift.Light.Ninety299.n284 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r280 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .degree 312 r281 r284

theorem r286 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(179/200),(627/5000),(9/50),(41/125)⟩ 917843251769212 Borcea.HighDrift.Light.Ninety299.n286 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r287 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,64,54,0,(179/200),(1299/10000),(9/50),(81/250)⟩ 58534184679323 Borcea.HighDrift.Light.Ninety299.n287 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r285 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .degree 312 r286 r287

theorem r279 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .radius (31/80) r280 r285

theorem r277 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .angle (3/4) r278 r279

theorem r288 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(949/1000),(1019/10000),(9/50),(169/500)⟩ 800007218285590 Borcea.HighDrift.Light.Ninety299.n288 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r276 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .ratio (2/5) r277 r288

theorem r290 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ ⟨.radial,128,108,0,(949/1000),(23/250),0,1⟩ 788452316699739 Borcea.HighDrift.Light.Ninety299.n290 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r297 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,32,64⟩ ⟨.split,128,107,0,(867/1000),(23/250),(3/20),(49/125)⟩ 903390655793727 Borcea.HighDrift.Light.Ninety299.n297 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r298 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(867/1000),(23/250),(3/20),(49/125)⟩ 992204548548058 Borcea.HighDrift.Light.Ninety299.n298 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r296 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  Receipt.splitBox _ .angle (7/8) r297 r298

theorem r299 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(179/200),(23/250),(3/20),(99/250)⟩ 890277243100110 Borcea.HighDrift.Light.Ninety299.n299 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r295 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  Receipt.splitBox _ .ratio (3/8) r296 r299

theorem r300 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(179/200),(23/250),(3/20),(97/250)⟩ 900636940749516 Borcea.HighDrift.Light.Ninety299.n300 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r294 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  Receipt.splitBox _ .degree 312 r295 r300

theorem r302 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(179/200),(469/5000),(3/20),(397/1000)⟩ 917843251769212 Borcea.HighDrift.Light.Ninety299.n302 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r303 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(179/200),(469/5000),(3/20),(389/1000)⟩ 823559365418727 Borcea.HighDrift.Light.Ninety299.n303 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r301 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  Receipt.splitBox _ .degree 312 r302 r303

theorem r293 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  Receipt.splitBox _ .radius (31/80) r294 r301

theorem r307 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ ⟨.split,128,107,0,(179/200),(23/250),(3/20),(599/1000)⟩ 1000985686258718 Borcea.HighDrift.Light.Ninety299.n307 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r308 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ ⟨.radial,128,107,0,(179/200),(469/5000),0,1⟩ 917843251769212 Borcea.HighDrift.Light.Ninety299.n308 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r306 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  Receipt.splitBox _ .radius (31/80) r307 r308

theorem r309 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ ⟨.split,128,107,0,(179/200),(23/250),(3/20),(583/1000)⟩ 909866052620410 Borcea.HighDrift.Light.Ninety299.n309 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r305 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  Receipt.splitBox _ .degree 312 r306 r309

theorem r311 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,128,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,128,0⟩ ⟨.marked,128,104,0,(179/200),(23/250),0,1⟩ 924237906363359 Borcea.HighDrift.Light.Ninety299.n311 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
