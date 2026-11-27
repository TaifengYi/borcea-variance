import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices18
import Borcea.EndpointHighNinetyBank.Part17

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r563 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,64,56,0,1,(104/625),(21/100),(91/250)⟩ 25794269847216 Borcea.HighDrift.Light.Ninety299.n563 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r565 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,128,113,0,1,(541/5000),0,1⟩ 382262972052251 Borcea.HighDrift.Light.Ninety299.n565 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r566 : Receipt ⟨⟨⟨(47/100),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(47/100),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,64,57,0,1,(289/2500),0,1⟩ 20787634913696 Borcea.HighDrift.Light.Ninety299.n566 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r564 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .radius (47/100) r565 r566

theorem r562 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r563 r564

theorem r560 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ :=
  Receipt.splitD _ 8 r561 r562

theorem r558 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ :=
  Receipt.splitD _ 4 r559 r560

theorem r526 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r527 r558

theorem r512 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitD _ 2 r513 r526

theorem r569 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,56,0,1,(1643/10000),(21/100),(13/40)⟩ 24732424927339 Borcea.HighDrift.Light.Ninety299.n569 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r571 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,32,28,0,1,(197/1250),(21/100),(33/100)⟩ 1857001898551 Borcea.HighDrift.Light.Ninety299.n571 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r573 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,32,28,0,1,(721/5000),(21/100),(339/1000)⟩ 1857001898551 Borcea.HighDrift.Light.Ninety299.n573 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r575 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,32,28,0,1,(587/5000),(9/50),(337/1000)⟩ 1857001898551 Borcea.HighDrift.Light.Ninety299.n575 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r576 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,64,56,0,1,(187/2000),0,1⟩ 24732424927339 Borcea.HighDrift.Light.Ninety299.n576 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r574 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r575 r576

theorem r572 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ :=
  Receipt.splitD _ 8 r573 r574

theorem r570 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ :=
  Receipt.splitD _ 4 r571 r572

theorem r568 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitD _ 2 r569 r570

theorem r578 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,16,14,0,1,(1913/10000),(6/25),(37/100)⟩ 68248437737 Borcea.HighDrift.Light.Ninety299.n578 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r580 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,16,14,0,1,(923/5000),(6/25),(187/500)⟩ 68248437737 Borcea.HighDrift.Light.Ninety299.n580 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r581 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ ⟨.radial,64,59,0,1,(541/5000),0,1⟩ 17364939662696 Borcea.HighDrift.Light.Ninety299.n581 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r579 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ :=
  Receipt.splitD _ 4 r580 r581

theorem r577 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitD _ 2 r578 r579

theorem r567 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r568 r577

theorem r511 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (1/2) r512 r567

theorem r443 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(31/32),1⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (49219/50000) r444 r511

theorem r121 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r122 r443

theorem r77 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (31/32) r78 r121

theorem r61 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (15/16) r62 r77

theorem r583 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,16,12,0,1,(831/10000),0,1⟩ 86138909382 Borcea.HighDrift.Light.Ninety299.n583 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r585 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,16,14,0,1,(89/1000),0,1⟩ 99048846758 Borcea.HighDrift.Light.Ninety299.n585 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r588 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,32,30,0,1,(23/250),(9/50),(19/50)⟩ 1556963176572 Borcea.HighDrift.Light.Ninety299.n588 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r589 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ ⟨.radial,64,60,0,1,(23/250),0,1⟩ 20254583814112 Borcea.HighDrift.Light.Ninety299.n589 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r587 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitD _ 2 r588 r589

theorem r590 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(213/2000),0,1⟩ 9004942514024 Borcea.HighDrift.Light.Ninety299.n590 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
