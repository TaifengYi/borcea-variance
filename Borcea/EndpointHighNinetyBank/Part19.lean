import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices19
import Borcea.EndpointHighNinetyBank.Part18

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r586 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r587 r590

theorem r584 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (31/32) r585 r586

theorem r582 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (15/16) r583 r584

theorem r60 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (11/20) r61 r582

theorem r52 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .angle (1/2) r53 r60

theorem r30 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(3/4),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (7/8) r31 r52

theorem r6 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (3/4) r7 r30

theorem r592 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,12,0,1,(237/5000),0,1⟩ 118001666941 Borcea.HighDrift.Light.Ninety299.n592 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r593 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(1/2)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,64,0,1,(89/1250),0,1⟩ 8911368125837 Borcea.HighDrift.Light.Ninety299.n593 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r591 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),1⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (3/4) r592 r593

theorem r5 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),1⟩,⟨(7/20),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (3/4) r6 r591

theorem r1 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (1/2) r2 r5

end Borcea.HighDrift.Ninety.Bank299
