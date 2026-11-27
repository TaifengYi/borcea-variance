import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices12
import Borcea.EndpointHighNinetyBank.Part11

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r368 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r369 r370

theorem r366 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r367 r368

theorem r360 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .radius (79/200) r361 r366

theorem r356 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r357 r360

theorem r254 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitBox _ .degree 349 r255 r356

theorem r375 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,128,109,0,(949/1000),(1719/10000),(6/25),(351/1000)⟩ 764849270270902 Borcea.HighDrift.Light.Ninety299.n375 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r376 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,64,55,0,(949/1000),(1761/10000),(6/25),(347/1000)⟩ 44252490700816 Borcea.HighDrift.Light.Ninety299.n376 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r374 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .degree 324 r375 r376

theorem r377 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,128,110,0,(949/1000),(901/5000),(6/25),(71/200)⟩ 665924901679056 Borcea.HighDrift.Light.Ninety299.n377 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r373 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .radius (17/40) r374 r377

theorem r381 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,0⟩ ⟨.radial,128,111,0,(949/1000),(62/625),0,1⟩ 640426275348350 Borcea.HighDrift.Light.Ninety299.n381 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r383 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,128,109,0,(949/1000),(74/625),(9/50),(69/200)⟩ 764849270270902 Borcea.HighDrift.Light.Ninety299.n383 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r385 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ ⟨.split,128,109,0,(949/1000),(62/625),(3/20),(103/250)⟩ 764849270270902 Borcea.HighDrift.Light.Ninety299.n385 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r386 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ ⟨.radial,128,109,0,(949/1000),(62/625),0,1⟩ 764849270270902 Borcea.HighDrift.Light.Ninety299.n386 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r384 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  Receipt.splitD _ 64 r385 r386

theorem r382 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r383 r384

theorem r380 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .angle (3/4) r381 r382

theorem r388 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,64,55,0,(949/1000),(1267/10000),(9/50),(339/1000)⟩ 44252490700816 Borcea.HighDrift.Light.Ninety299.n388 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r389 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ ⟨.radial,128,109,0,(949/1000),(62/625),0,1⟩ 610352358312443 Borcea.HighDrift.Light.Ninety299.n389 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r387 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r388 r389

theorem r379 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .degree 324 r380 r387

theorem r392 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,64,55,0,(949/1000),(1267/10000),(9/50),(349/1000)⟩ 46443177371970 Borcea.HighDrift.Light.Ninety299.n392 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r393 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ ⟨.radial,128,110,0,(949/1000),(1029/10000),0,1⟩ 665924901679056 Borcea.HighDrift.Light.Ninety299.n393 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r391 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r392 r393

theorem r394 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,128,113,0,(949/1000),(1029/10000),0,1⟩ 609955284004418 Borcea.HighDrift.Light.Ninety299.n394 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r390 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .degree 324 r391 r394

theorem r378 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .radius (17/40) r379 r390

theorem r372 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r373 r378

theorem r396 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,64,55,0,(949/1000),(449/2500),(6/25),(87/250)⟩ 36507436042170 Borcea.HighDrift.Light.Ninety299.n396 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r398 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,64,55,0,(949/1000),(669/5000),(9/50),(337/1000)⟩ 36507436042170 Borcea.HighDrift.Light.Ninety299.n398 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r400 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ ⟨.radial,128,110,0,(949/1000),(62/625),0,1⟩ 509709061061037 Borcea.HighDrift.Light.Ninety299.n400 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r401 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ ⟨.radial,64,55,0,(949/1000),(1029/10000),0,1⟩ 29356027946919 Borcea.HighDrift.Light.Ninety299.n401 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
