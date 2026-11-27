import Borcea.EndpointMedium299.Prices11
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part10
import Borcea.EndpointMedium400.Part04
import Borcea.EndpointMedium400.Part05

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem cell2133 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,54,(7559/10000),(623/1000),-1⟩ 13807908887500 Borcea.HighDrift.Light.Remaining299.n2133 (by decide +kernel)

theorem r2131 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2132 cell2133 (by decide +kernel) (by decide +kernel)

theorem r2123 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2124 r2131 (by decide +kernel) (by decide +kernel)

theorem cell2134 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,108,(3601/5000),(29/40),-1⟩ 244319526320820 Borcea.HighDrift.Light.Remaining299.n2134 (by decide +kernel)

theorem r2122 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2123 cell2134 (by decide +kernel) (by decide +kernel)

theorem cell2139 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(11/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(11/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,109,(1873/2500),(541/1000),-1⟩ 272220421437338 Borcea.HighDrift.Light.Remaining299.n2139 (by decide +kernel)

theorem cell2140 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,55,(1873/2500),(113/200),-1⟩ 15154690004862 Borcea.HighDrift.Light.Remaining299.n2140 (by decide +kernel)

theorem r2138 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (11/16) cell2139 cell2140 (by decide +kernel) (by decide +kernel)

theorem cell2141 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,55,(1873/2500),(113/200),-1⟩ 13075649232281 Borcea.HighDrift.Light.Remaining299.n2141 (by decide +kernel)

theorem r2137 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2138 cell2141 (by decide +kernel) (by decide +kernel)

theorem cell2142 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,109,(909/1250),(623/1000),-1⟩ 220305969796419 Borcea.HighDrift.Light.Remaining299.n2142 (by decide +kernel)

theorem r2136 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2137 cell2142 (by decide +kernel) (by decide +kernel)

theorem cell2143 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,55,(1383/2000),(29/40),-1⟩ 11877916898668 Borcea.HighDrift.Light.Remaining299.n2143 (by decide +kernel)

theorem r2135 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2136 cell2143 (by decide +kernel) (by decide +kernel)

theorem r2121 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (80469/100000) r2122 r2135 (by decide +kernel) (by decide +kernel)

theorem r2144 : WindowCover (1/2) 399 ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2120 : WindowCover (1/2) 399 ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2121) r2144 (by decide +kernel) (by decide +kernel)

theorem r2070 : WindowCover (1/2) 399 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (5/8) r2071 r2120 (by decide +kernel) (by decide +kernel)

theorem cell2155 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,54,(486/625),(61/100),-1⟩ 16261381876543 Borcea.HighDrift.Light.Remaining299.n2155 (by decide +kernel)

theorem cell2156 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨32,27,(486/625),(61/100),-1⟩ 879180112622 Borcea.HighDrift.Light.Remaining299.n2156 (by decide +kernel)

theorem r2154 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2155 cell2156 (by decide +kernel) (by decide +kernel)

theorem cell2157 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,54,(7559/10000),(673/1000),-1⟩ 12912219608381 Borcea.HighDrift.Light.Remaining299.n2157 (by decide +kernel)

theorem r2153 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2154 cell2157 (by decide +kernel) (by decide +kernel)

theorem cell2159 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,55,(1873/2500),(61/100),-1⟩ 12326772374765 Borcea.HighDrift.Light.Remaining299.n2159 (by decide +kernel)

theorem cell2160 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,28,(909/1250),(673/1000),-1⟩ 788945368600 Borcea.HighDrift.Light.Remaining299.n2160 (by decide +kernel)

theorem r2158 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2159 cell2160 (by decide +kernel) (by decide +kernel)

theorem r2152 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (80469/100000) r2153 r2158 (by decide +kernel) (by decide +kernel)

theorem r2151 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2152 Borcea.MediumShape.Band400.cell2161 (by decide +kernel) (by decide +kernel)

theorem r2150 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2151 Borcea.MediumShape.Band400.cell2162 (by decide +kernel) (by decide +kernel)

theorem cell2166 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,128,(1873/2500),(163/250),64⟩ 174359062801730 Borcea.HighDrift.Light.Remaining299.n2166 (by decide +kernel)

theorem cell2167 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,64,(909/1250),(719/1000),64⟩ 9503671763869 Borcea.HighDrift.Light.Remaining299.n2167 (by decide +kernel)

theorem r2165 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2166 cell2167 (by decide +kernel) (by decide +kernel)

theorem r2164 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2165 Borcea.MediumShape.Band400.cell2168 (by decide +kernel) (by decide +kernel)

theorem cell2170 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,127,(1383/2000),(837/1000),48⟩ 172160378697017 Borcea.HighDrift.Light.Remaining299.n2170 (by decide +kernel)

theorem r2169 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 cell2170 Borcea.MediumShape.Band400.cell2171 (by decide +kernel) (by decide +kernel)

theorem r2163 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2164 r2169 (by decide +kernel) (by decide +kernel)

theorem r2149 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r2150 r2163 (by decide +kernel) (by decide +kernel)

theorem r2069 : WindowCover (1/2) 399 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/4) r2070 (WindowCover.known r2149) (by decide +kernel) (by decide +kernel)

theorem r2061 : WindowCover (1/2) 399 ⟨⟨(2334/3125),(69/80)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (1/2) (WindowCover.known r2062) r2069 (by decide +kernel) (by decide +kernel)

theorem r1927 : WindowCover (1/2) 399 ⟨⟨(101/160),(69/80)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (2334/3125) r1928 r2061 (by decide +kernel) (by decide +kernel)

theorem r3 : WindowCover (1/2) 399 ⟨⟨(2/5),(69/80)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (101/160) r4 r1927 (by decide +kernel) (by decide +kernel)

theorem r2174 : Receipt ⟨⟨(69/80),(53/40)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2547/5000) (by decide +kernel) (by decide +kernel)

theorem r2178 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3189/5000) (by decide +kernel) (by decide +kernel)

theorem r2181 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (6727/10000) (by decide +kernel) (by decide +kernel)

theorem r2185 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (7213/10000) (by decide +kernel) (by decide +kernel)

theorem cell2186 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,98,(3497/5000),(509/1000),0⟩ 294523398099039 Borcea.HighDrift.Light.Remaining299.n2186 (by decide +kernel)

theorem r2184 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2185 cell2186 (by decide +kernel) (by decide +kernel)

theorem r2189 : Receipt ⟨⟨(2876/3125),(94923/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (7077/10000) (by decide +kernel) (by decide +kernel)

theorem cell2190 : Receipt ⟨⟨(94923/100000),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(94923/100000),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,100,(6943/10000),(461/1000),0⟩ 259516877617443 Borcea.HighDrift.Light.Remaining299.n2190 (by decide +kernel)

theorem r2188 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (94923/100000) r2189 cell2190 (by decide +kernel) (by decide +kernel)

theorem cell2192 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,100,(6727/10000),(509/1000),0⟩ 282234012487152 Borcea.HighDrift.Light.Remaining299.n2192 (by decide +kernel)

theorem cell2193 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨32,25,(6727/10000),(509/1000),0⟩ 1051647891981 Borcea.HighDrift.Light.Remaining299.n2193 (by decide +kernel)

theorem r2191 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2192 cell2193 (by decide +kernel) (by decide +kernel)

theorem r2187 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2188 r2191 (by decide +kernel) (by decide +kernel)

theorem r2183 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2876/3125) r2184 r2187 (by decide +kernel) (by decide +kernel)

theorem r2194 : WindowCover (1/2) 399 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2182 : WindowCover (1/2) 399 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2183) r2194 (by decide +kernel) (by decide +kernel)

theorem r2180 : WindowCover (1/2) 399 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (7/16) (WindowCover.known r2181) r2182 (by decide +kernel) (by decide +kernel)

theorem cell2199 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,97,(6639/10000),(74/125),0⟩ 283655211931046 Borcea.HighDrift.Light.Remaining299.n2199 (by decide +kernel)

end Borcea.MediumShape.Full299
