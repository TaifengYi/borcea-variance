import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices10
import Borcea.EndpointHighNinetyBank.Part09

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r312 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,128,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,128,0⟩ ⟨.marked,128,102,0,(179/200),(23/250),0,1⟩ 794373356172590 Borcea.HighDrift.Light.Ninety299.n312 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r310 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,128,0⟩ :=
  Receipt.splitBox _ .degree 312 r311 r312

theorem r304 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ :=
  Receipt.splitD _ 128 r305 r310

theorem r292 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r293 r304

theorem r314 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(949/1000),(23/250),(3/20),(203/500)⟩ 800007218285590 Borcea.HighDrift.Light.Ninety299.n314 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r315 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ ⟨.marked,128,104,0,(949/1000),(23/250),0,1⟩ 712952709374041 Borcea.HighDrift.Light.Ninety299.n315 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r313 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r314 r315

theorem r291 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitBox _ .ratio (2/5) r292 r313

theorem r289 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  Receipt.splitBox _ .angle (3/4) r290 r291

theorem r275 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r276 r289

theorem r318 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(949/1000),(551/5000),(9/50),(329/1000)⟩ 818100823706779 Borcea.HighDrift.Light.Ninety299.n318 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r319 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(949/1000),(1143/10000),(9/50),(331/1000)⟩ 746278869338360 Borcea.HighDrift.Light.Ninety299.n319 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r317 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .radius (31/80) r318 r319

theorem r321 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ ⟨.radial,64,54,0,(949/1000),(23/250),0,1⟩ 43257484264863 Borcea.HighDrift.Light.Ninety299.n321 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r324 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(179/200),(23/250),(3/20),(191/500)⟩ 826429921793479 Borcea.HighDrift.Light.Ninety299.n324 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r326 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,64,128⟩ ⟨.split,128,107,0,(179/200),(23/250),(3/20),(71/125)⟩ 826429921793479 Borcea.HighDrift.Light.Ninety299.n326 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r327 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,128,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,128,0⟩ ⟨.marked,128,103,0,(179/200),(23/250),0,1⟩ 741108193897561 Borcea.HighDrift.Light.Ninety299.n327 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r325 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,64,0⟩ :=
  Receipt.splitD _ 128 r326 r327

theorem r323 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r324 r325

theorem r328 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,0⟩ ⟨.radial,128,107,0,(949/1000),(23/250),0,1⟩ 639320406405632 Borcea.HighDrift.Light.Ninety299.n328 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r322 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitBox _ .ratio (2/5) r323 r328

theorem r320 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  Receipt.splitBox _ .angle (3/4) r321 r322

theorem r316 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r317 r320

theorem r274 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .degree 324 r275 r316

theorem r333 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ ⟨.split,64,54,0,(179/200),(1299/10000),(9/50),(331/1000)⟩ 44913972078217 Borcea.HighDrift.Light.Ninety299.n333 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r335 : Receipt ⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,128,108,0,(179/200),(1299/10000),(9/50),(33/100)⟩ 870100112432276 Borcea.HighDrift.Light.Ninety299.n335 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r336 : Receipt ⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,128,108,0,(179/200),(84/625),(9/50),(331/1000)⟩ 796683929785672 Borcea.HighDrift.Light.Ninety299.n336 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r334 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .radius (161/400) r335 r336

theorem r332 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .angle (3/4) r333 r334

theorem r337 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,64,54,0,(949/1000),(551/5000),(9/50),(171/500)⟩ 48011051465089 Borcea.HighDrift.Light.Ninety299.n337 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r331 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  Receipt.splitBox _ .ratio (2/5) r332 r337

theorem r339 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ ⟨.radial,128,108,0,(949/1000),(239/2500),0,1⟩ 655043935285688 Borcea.HighDrift.Light.Ninety299.n339 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r343 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,108,0,(179/200),(239/2500),(3/20),(2/5)⟩ 879489061487092 Borcea.HighDrift.Light.Ninety299.n343 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
