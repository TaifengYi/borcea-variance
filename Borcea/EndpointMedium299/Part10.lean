import Borcea.EndpointMedium299.Prices10
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part09

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem cell2083 : Receipt ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,54,(7559/10000),(569/1000),-1⟩ 21912622983823 Borcea.HighDrift.Light.Remaining299.n2083 (by decide +kernel)

theorem r2081 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (77579/100000) cell2082 cell2083 (by decide +kernel) (by decide +kernel)

theorem cell2084 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,54,(7559/10000),(569/1000),-1⟩ 17591647492753 Borcea.HighDrift.Light.Remaining299.n2084 (by decide +kernel)

theorem r2080 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2081 cell2084 (by decide +kernel) (by decide +kernel)

theorem r2076 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2077 r2080 (by decide +kernel) (by decide +kernel)

theorem r2074 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) r2075 r2076 (by decide +kernel) (by decide +kernel)

theorem cell2087 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,25,(3601/5000),(157/250),0⟩ 791304045610 Borcea.HighDrift.Light.Remaining299.n2087 (by decide +kernel)

theorem cell2089 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,101,(3601/5000),(157/250),0⟩ 379391508875890 Borcea.HighDrift.Light.Remaining299.n2089 (by decide +kernel)

theorem cell2090 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨32,25,(3601/5000),(157/250),0⟩ 1277552170174 Borcea.HighDrift.Light.Remaining299.n2090 (by decide +kernel)

theorem r2088 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell2089 cell2090 (by decide +kernel) (by decide +kernel)

theorem r2086 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2087 r2088 (by decide +kernel) (by decide +kernel)

theorem cell2092 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,107,(3601/5000),(331/500),0⟩ 328538542113327 Borcea.HighDrift.Light.Remaining299.n2092 (by decide +kernel)

theorem cell2093 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨32,27,(3601/5000),(331/500),-1⟩ 1145907074087 Borcea.HighDrift.Light.Remaining299.n2093 (by decide +kernel)

theorem r2091 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2092 cell2093 (by decide +kernel) (by decide +kernel)

theorem r2085 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) r2086 r2091 (by decide +kernel) (by decide +kernel)

theorem r2073 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2074 r2085 (by decide +kernel) (by decide +kernel)

theorem cell2098 : Receipt ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,54,(7633/10000),(129/250),0⟩ 21473305923128 Borcea.HighDrift.Light.Remaining299.n2098 (by decide +kernel)

theorem cell2099 : Receipt ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,109,(1873/2500),(129/250),-1⟩ 297182751929370 Borcea.HighDrift.Light.Remaining299.n2099 (by decide +kernel)

theorem r2097 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (521/625) cell2098 cell2099 (by decide +kernel) (by decide +kernel)

theorem cell2100 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,55,(1873/2500),(129/250),-1⟩ 16874805911227 Borcea.HighDrift.Light.Remaining299.n2100 (by decide +kernel)

theorem r2096 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2097 cell2100 (by decide +kernel) (by decide +kernel)

theorem cell2103 : Receipt ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,54,(1483/2000),(569/1000),0⟩ 21013640956895 Borcea.HighDrift.Light.Remaining299.n2103 (by decide +kernel)

theorem cell2104 : Receipt ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,109,(909/1250),(569/1000),-1⟩ 288505746959374 Borcea.HighDrift.Light.Remaining299.n2104 (by decide +kernel)

theorem r2102 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (521/625) cell2103 cell2104 (by decide +kernel) (by decide +kernel)

theorem cell2105 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,54,(909/1250),(569/1000),0⟩ 15942137687939 Borcea.HighDrift.Light.Remaining299.n2105 (by decide +kernel)

theorem r2101 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2102 cell2105 (by decide +kernel) (by decide +kernel)

theorem r2095 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2096 r2101 (by decide +kernel) (by decide +kernel)

theorem cell2107 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,103,(1383/2000),(157/250),0⟩ 297604129638831 Borcea.HighDrift.Light.Remaining299.n2107 (by decide +kernel)

theorem cell2108 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,54,(1383/2000),(331/500),0⟩ 15836196428745 Borcea.HighDrift.Light.Remaining299.n2108 (by decide +kernel)

theorem r2106 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) cell2107 cell2108 (by decide +kernel) (by decide +kernel)

theorem r2094 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2095 r2106 (by decide +kernel) (by decide +kernel)

theorem r2072 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (80469/100000) r2073 r2094 (by decide +kernel) (by decide +kernel)

theorem r2109 : WindowCover (1/2) 399 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2071 : WindowCover (1/2) 399 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2072) r2109 (by decide +kernel) (by decide +kernel)

theorem cell2127 : Receipt ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,54,(8039/10000),(267/500),-1⟩ 20082039348360 Borcea.HighDrift.Light.Remaining299.n2127 (by decide +kernel)

theorem cell2128 : Receipt ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,54,(7919/10000),(113/200),-1⟩ 19615731246651 Borcea.HighDrift.Light.Remaining299.n2128 (by decide +kernel)

theorem r2126 : Receipt ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2127 cell2128 (by decide +kernel) (by decide +kernel)

theorem cell2129 : Receipt ⟨⟨(77579/100000),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(77579/100000),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,108,(486/625),(113/200),-1⟩ 299381318962894 Borcea.HighDrift.Light.Remaining299.n2129 (by decide +kernel)

theorem r2125 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (77579/100000) r2126 cell2129 (by decide +kernel) (by decide +kernel)

theorem cell2130 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,108,(7559/10000),(623/1000),-1⟩ 298618449982282 Borcea.HighDrift.Light.Remaining299.n2130 (by decide +kernel)

theorem r2124 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2125 cell2130 (by decide +kernel) (by decide +kernel)

theorem cell2132 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,108,(486/625),(113/200),-1⟩ 247713779422094 Borcea.HighDrift.Light.Remaining299.n2132 (by decide +kernel)

end Borcea.MediumShape.Full299
