import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices03
import Borcea.EndpointHighNinetyBank.Part02

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r84 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (79/200) r85 r86

theorem r87 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,24,0,(927/1000),(89/1000),0,1⟩ 3074475171728 Borcea.HighDrift.Light.Ninety299.n87 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r83 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (2/5) r84 r87

theorem r89 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ ⟨.gaussian,128,102,0,(467/500),(181/2000),0,1⟩ 661323943511739 Borcea.HighDrift.Light.Ninety299.n89 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r94 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(48047/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(48047/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ ⟨.gaussian,64,49,0,(877/1000),(181/2000),0,1⟩ 56255410136300 Borcea.HighDrift.Light.Ninety299.n94 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r96 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,0⟩ ⟨.gaussian,128,103,0,(881/1000),(57/625),0,1⟩ 917886512175099 Borcea.HighDrift.Light.Ninety299.n96 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r97 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,0⟩ ⟨.gaussian,64,52,0,(881/1000),(57/625),0,1⟩ 57842632736462 Borcea.HighDrift.Light.Ninety299.n97 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r95 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 312 r96 r97

theorem r93 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (48047/50000) r94 r95

theorem r98 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ ⟨.gaussian,64,50,0,(467/500),(181/2000),0,1⟩ 44660230396168 Borcea.HighDrift.Light.Ninety299.n98 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r92 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (2/5) r93 r98

theorem r99 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ ⟨.gaussian,64,52,0,(467/500),(181/2000),0,1⟩ 53842377747252 Borcea.HighDrift.Light.Ninety299.n99 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r91 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 324 r92 r99

theorem r101 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ ⟨.gaussian,128,104,0,(467/500),(941/10000),0,1⟩ 810712754510751 Borcea.HighDrift.Light.Ninety299.n101 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r102 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ ⟨.gaussian,64,51,0,(467/500),(941/10000),0,1⟩ 42986891996922 Borcea.HighDrift.Light.Ninety299.n102 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r100 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 324 r101 r102

theorem r90 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (79/200) r91 r100

theorem r88 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .angle (3/4) r89 r90

theorem r82 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (95313/100000) r83 r88

theorem r103 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,104,0,(467/500),(89/1000),0,1⟩ 695264428503423 Borcea.HighDrift.Light.Ninety299.n103 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r81 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r82 r103

theorem r104 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,51,0,1,(89/1000),0,1⟩ 33860633922141 Borcea.HighDrift.Light.Ninety299.n104 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r80 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r81 r104

theorem r108 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,49,0,(927/1000),(12/125),0,1⟩ 43012672093547 Borcea.HighDrift.Light.Ninety299.n108 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r110 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,105,0,(467/500),(61/625),0,1⟩ 701014347553451 Borcea.HighDrift.Light.Ninety299.n110 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r111 : Receipt ⟨⟨⟨(17/40),(11/25)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(17/40),(11/25)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,53,0,(467/500),(253/2500),0,1⟩ 41733496795155 Borcea.HighDrift.Light.Ninety299.n111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r109 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (17/40) r110 r111

theorem r107 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (95313/100000) r108 r109

theorem r112 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,52,0,(467/500),(12/125),0,1⟩ 32868610238651 Borcea.HighDrift.Light.Ninety299.n112 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r106 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r107 r112

theorem r113 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,26,0,1,(12/125),0,1⟩ 1799499790814 Borcea.HighDrift.Light.Ninety299.n113 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
