import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices04
import Borcea.EndpointHighNinetyBank.Part03

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r105 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r106 r113

theorem r79 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (41/100) r80 r105

theorem r117 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,107,0,(467/500),(1031/10000),0,1⟩ 559351307584771 Borcea.HighDrift.Light.Ninety299.n117 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r118 : Receipt ⟨⟨⟨(47/100),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(47/100),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,54,0,(467/500),(1101/10000),0,1⟩ 28461590942678 Borcea.HighDrift.Light.Ninety299.n118 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r116 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (47/100) r117 r118

theorem r119 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,54,0,(467/500),(1031/10000),0,1⟩ 26521507421949 Borcea.HighDrift.Light.Ninety299.n119 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r115 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r116 r119

theorem r120 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,27,0,1,(1031/10000),0,1⟩ 1603014622134 Borcea.HighDrift.Light.Ninety299.n120 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r114 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r115 r120

theorem r78 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r79 r114

theorem r129 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ ⟨.split,128,107,0,(179/200),(2213/10000),(27/100),(319/1000)⟩ 752558408182734 Borcea.HighDrift.Light.Ninety299.n129 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r130 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ ⟨.split,32,27,0,(949/1000),(2023/10000),(6/25),(61/200)⟩ 2022062670422 Borcea.HighDrift.Light.Ninety299.n130 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r128 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (2/5) r129 r130

theorem r137 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ ⟨.split,128,107,0,(867/1000),(577/2500),(27/100),(313/1000)⟩ 903390655793727 Borcea.HighDrift.Light.Ninety299.n137 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r139 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(29/80)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(29/80)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(213/250),(471/2000),(27/100),(311/1000)⟩ 960934209153430 Borcea.HighDrift.Light.Ninety299.n139 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r140 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(29/80),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(29/80),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(867/1000),(577/2500),(27/100),(313/1000)⟩ 941892858038690 Borcea.HighDrift.Light.Ninety299.n140 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r138 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (29/80) r139 r140

theorem r136 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .angle (7/8) r137 r138

theorem r141 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(867/1000),(231/1000),(27/100),(313/1000)⟩ 893867923956158 Borcea.HighDrift.Light.Ninety299.n141 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r135 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 312 r136 r141

theorem r142 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(179/200),(2213/10000),(27/100),(159/500)⟩ 890277243100110 Borcea.HighDrift.Light.Ninety299.n142 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r134 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (3/8) r135 r142

theorem r145 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(867/1000),(1177/5000),(27/100),(157/500)⟩ 913347627108732 Borcea.HighDrift.Light.Ninety299.n145 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r146 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,64,54,0,(867/1000),(2357/10000),(27/100),(157/500)⟩ 58508854011268 Borcea.HighDrift.Light.Ninety299.n146 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r144 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 312 r145 r146

theorem r147 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(179/200),(1129/5000),(27/100),(319/1000)⟩ 812186689604374 Borcea.HighDrift.Light.Ninety299.n147 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r143 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (3/8) r144 r147

theorem r133 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (31/80) r134 r143

theorem r149 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(179/200),(1109/5000),(27/100),(317/1000)⟩ 818100823706779 Borcea.HighDrift.Light.Ninety299.n149 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r150 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,64,54,0,(179/200),(2263/10000),(27/100),(319/1000)⟩ 53091025151541 Borcea.HighDrift.Light.Ninety299.n150 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
