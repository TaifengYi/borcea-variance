import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices11
import Borcea.EndpointHighNinetyBank.Part10

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r344 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,108,0,(179/200),(239/2500),(3/20),(49/125)⟩ 786267071466009 Borcea.HighDrift.Light.Ninety299.n344 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r342 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  Receipt.splitBox _ .degree 312 r343 r344

theorem r347 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ ⟨.split,128,108,0,(179/200),(239/2500),(3/20),(601/1000)⟩ 879489061487092 Borcea.HighDrift.Light.Ninety299.n347 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r348 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ ⟨.split,64,54,0,(179/200),(239/2500),(3/20),(73/125)⟩ 54183298396383 Borcea.HighDrift.Light.Ninety299.n348 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r346 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,128⟩ :=
  Receipt.splitBox _ .degree 312 r347 r348

theorem r349 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,128,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,128,0⟩ ⟨.marked,128,104,0,(179/200),(239/2500),0,1⟩ 778446072215100 Borcea.HighDrift.Light.Ninety299.n349 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r345 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ :=
  Receipt.splitD _ 128 r346 r349

theorem r341 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r342 r345

theorem r350 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ ⟨.radial,128,108,0,(949/1000),(239/2500),0,1⟩ 689501672351646 Borcea.HighDrift.Light.Ninety299.n350 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r340 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitBox _ .ratio (2/5) r341 r350

theorem r338 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  Receipt.splitBox _ .angle (3/4) r339 r340

theorem r330 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r331 r338

theorem r352 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,128,108,0,(949/1000),(74/625),(9/50),(67/200)⟩ 710142205974914 Borcea.HighDrift.Light.Ninety299.n352 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r354 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,64⟩ ⟨.split,128,108,0,(949/1000),(239/2500),(3/20),(197/500)⟩ 710142205974914 Borcea.HighDrift.Light.Ninety299.n354 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r355 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,64,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,64,0⟩ ⟨.marked,128,107,0,(949/1000),(239/2500),0,1⟩ 687318696184349 Borcea.HighDrift.Light.Ninety299.n355 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r353 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r354 r355

theorem r351 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r352 r353

theorem r329 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .degree 324 r330 r351

theorem r273 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .radius (79/200) r274 r329

theorem r255 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r256 r273

theorem r358 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,128,107,0,(949/1000),(1631/10000),(21/100),(39/125)⟩ 679320314765183 Borcea.HighDrift.Light.Ninety299.n358 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r359 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,64,54,0,(949/1000),(857/5000),(21/100),(79/250)⟩ 39973936014093 Borcea.HighDrift.Light.Ninety299.n359 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r357 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .radius (79/200) r358 r359

theorem r362 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,128,107,0,(949/1000),(1173/10000),(9/50),(13/40)⟩ 679320314765183 Borcea.HighDrift.Light.Ninety299.n362 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r364 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ ⟨.split,128,107,0,(949/1000),(23/250),(3/20),(189/500)⟩ 679320314765183 Borcea.HighDrift.Light.Ninety299.n364 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r365 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ ⟨.radial,128,109,0,(949/1000),(23/250),0,1⟩ 726202858679873 Borcea.HighDrift.Light.Ninety299.n365 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r363 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r364 r365

theorem r361 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r362 r363

theorem r367 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,64,54,0,(949/1000),(251/2000),(9/50),(329/1000)⟩ 39973936014093 Borcea.HighDrift.Light.Ninety299.n367 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r369 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ ⟨.split,64,54,0,(949/1000),(239/2500),(3/20),(191/500)⟩ 39973936014093 Borcea.HighDrift.Light.Ninety299.n369 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r370 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ ⟨.radial,64,55,0,(949/1000),(239/2500),0,1⟩ 43228964257508 Borcea.HighDrift.Light.Ninety299.n370 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
