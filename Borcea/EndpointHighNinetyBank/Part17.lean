import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices17
import Borcea.EndpointHighNinetyBank.Part16

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r529 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 349 r530 r531

theorem r532 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,55,0,1,(479/2500),(6/25),(42/125)⟩ 31263011006859 Borcea.HighDrift.Light.Ninety299.n532 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r528 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (41/100) r529 r532

theorem r535 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ ⟨.split,16,14,0,1,(102/625),(21/100),(81/250)⟩ 121846649120 Borcea.HighDrift.Light.Ninety299.n535 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r536 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,8,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,8,0⟩ ⟨.radial,32,29,0,1,(187/2000),0,1⟩ 1904821672528 Borcea.HighDrift.Light.Ninety299.n536 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r534 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,4,0⟩ :=
  Receipt.splitD _ 8 r535 r536

theorem r540 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,64,54,0,1,(102/625),(21/100),(157/500)⟩ 41420037579633 Borcea.HighDrift.Light.Ninety299.n540 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r541 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,32,27,0,1,(167/1000),(21/100),(311/1000)⟩ 1998826918758 Borcea.HighDrift.Light.Ninety299.n541 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r539 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 349 r540 r541

theorem r542 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ ⟨.split,64,55,0,1,(891/5000),(6/25),(173/500)⟩ 31263011006859 Borcea.HighDrift.Light.Ninety299.n542 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r538 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .radius (41/100) r539 r542

theorem r546 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,64,54,0,1,(341/2500),(21/100),(167/500)⟩ 41420037579633 Borcea.HighDrift.Light.Ninety299.n546 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r547 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,32,27,0,1,(1441/10000),(21/100),(41/125)⟩ 1998826918758 Borcea.HighDrift.Light.Ninety299.n547 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r545 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .degree 349 r546 r547

theorem r550 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,32⟩ ⟨.split,64,54,0,1,(187/2000),(3/20),(329/1000)⟩ 41420037579633 Borcea.HighDrift.Light.Ninety299.n550 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r551 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,32,0⟩ ⟨.radial,128,109,0,1,(187/2000),0,1⟩ 642672954126202 Borcea.HighDrift.Light.Ninety299.n551 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r549 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r550 r551

theorem r552 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ ⟨.radial,128,111,0,1,(187/2000),0,1⟩ 460656102592991 Borcea.HighDrift.Light.Ninety299.n552 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r548 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .degree 349 r549 r552

theorem r544 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r545 r548

theorem r554 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,16⟩ ⟨.split,64,55,0,1,(757/5000),(21/100),(43/125)⟩ 31263011006859 Borcea.HighDrift.Light.Ninety299.n554 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r556 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ ⟨.radial,128,111,0,1,(63/625),0,1⟩ 484258206971494 Borcea.HighDrift.Light.Ninety299.n556 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r557 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ ⟨.radial,64,56,0,1,(63/625),0,1⟩ 22517393374235 Borcea.HighDrift.Light.Ninety299.n557 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r555 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .degree 349 r556 r557

theorem r553 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r554 r555

theorem r543 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,0⟩ :=
  Receipt.splitBox _ .radius (41/100) r544 r553

theorem r537 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,0⟩ :=
  Receipt.splitD _ 8 r538 r543

theorem r533 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ :=
  Receipt.splitBox _ .angle (3/4) r534 r537

theorem r527 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ :=
  Receipt.splitD _ 4 r528 r533

theorem r559 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,56,0,1,(1033/5000),(6/25),(89/250)⟩ 25794269847216 Borcea.HighDrift.Light.Ninety299.n559 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r561 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,64,56,0,1,(483/2500),(6/25),(183/500)⟩ 25794269847216 Borcea.HighDrift.Light.Ninety299.n561 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
