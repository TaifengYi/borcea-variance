import Borcea.EndpointMedium299.Prices12
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part11
import Borcea.EndpointMedium400.Part05

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem cell2200 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,99,(3189/5000),(74/125),0⟩ 260774121978519 Borcea.HighDrift.Light.Remaining299.n2200 (by decide +kernel)

theorem r2198 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2876/3125) cell2199 cell2200 (by decide +kernel) (by decide +kernel)

theorem r2197 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2198 Borcea.MediumShape.Band400.cell2201 (by decide +kernel) (by decide +kernel)

theorem r2179 : WindowCover (1/2) 399 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (25833/100000) r2180 (WindowCover.known r2197) (by decide +kernel) (by decide +kernel)

theorem r2177 : WindowCover (1/2) 399 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/8) (WindowCover.known r2178) r2179 (by decide +kernel) (by decide +kernel)

theorem r2204 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (6231/10000) (by decide +kernel) (by decide +kernel)

theorem r2209 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1337/2000) (by decide +kernel) (by decide +kernel)

theorem cell2212 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,51,(1361/2000),(109/250),0⟩ 17080849291329 Borcea.HighDrift.Light.Remaining299.n2212 (by decide +kernel)

theorem cell2213 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,51,(1337/2000),(461/1000),0⟩ 16740442757051 Borcea.HighDrift.Light.Remaining299.n2213 (by decide +kernel)

theorem r2211 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2212 cell2213 (by decide +kernel) (by decide +kernel)

theorem cell2214 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,51,(1337/2000),(461/1000),0⟩ 13967650500046 Borcea.HighDrift.Light.Remaining299.n2214 (by decide +kernel)

theorem r2210 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2211 cell2214 (by decide +kernel) (by decide +kernel)

theorem r2208 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/16) r2209 r2210 (by decide +kernel) (by decide +kernel)

theorem cell2216 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,26,(6473/10000),(509/1000),0⟩ 727510683255 Borcea.HighDrift.Light.Remaining299.n2216 (by decide +kernel)

theorem cell2218 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,101,(6473/10000),(509/1000),0⟩ 273930759863217 Borcea.HighDrift.Light.Remaining299.n2218 (by decide +kernel)

theorem cell2219 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,51,(6473/10000),(509/1000),0⟩ 12798590675392 Borcea.HighDrift.Light.Remaining299.n2219 (by decide +kernel)

theorem r2217 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell2218 cell2219 (by decide +kernel) (by decide +kernel)

theorem r2215 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2216 r2217 (by decide +kernel) (by decide +kernel)

theorem r2207 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2208 r2215 (by decide +kernel) (by decide +kernel)

theorem cell2223 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,103,(1311/2000),(109/250),0⟩ 237923748854021 Borcea.HighDrift.Light.Remaining299.n2223 (by decide +kernel)

theorem cell2224 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,103,(3219/5000),(461/1000),0⟩ 232295303206551 Borcea.HighDrift.Light.Remaining299.n2224 (by decide +kernel)

theorem r2222 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2223 cell2224 (by decide +kernel) (by decide +kernel)

theorem cell2225 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,52,(3219/5000),(461/1000),0⟩ 13678487457029 Borcea.HighDrift.Light.Remaining299.n2225 (by decide +kernel)

theorem r2221 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2222 cell2225 (by decide +kernel) (by decide +kernel)

theorem cell2228 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,96,(6231/10000),(119/250),0⟩ 261227044681057 Borcea.HighDrift.Light.Remaining299.n2228 (by decide +kernel)

theorem cell2229 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,52,(6231/10000),(509/1000),0⟩ 13836208376784 Borcea.HighDrift.Light.Remaining299.n2229 (by decide +kernel)

theorem r2227 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/16) cell2228 cell2229 (by decide +kernel) (by decide +kernel)

theorem cell2230 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,52,(6231/10000),(509/1000),0⟩ 12442346681899 Borcea.HighDrift.Light.Remaining299.n2230 (by decide +kernel)

theorem r2226 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2227 cell2230 (by decide +kernel) (by decide +kernel)

theorem r2220 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2221 r2226 (by decide +kernel) (by decide +kernel)

theorem r2206 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (51797/50000) r2207 r2220 (by decide +kernel) (by decide +kernel)

theorem r2231 : WindowCover (1/2) 399 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2205 : WindowCover (1/2) 399 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2206) r2231 (by decide +kernel) (by decide +kernel)

theorem r2203 : WindowCover (1/2) 399 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/8) (WindowCover.known r2204) r2205 (by decide +kernel) (by decide +kernel)

theorem r2239 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (613/1000) (by decide +kernel) (by decide +kernel)

theorem cell2241 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(7/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(7/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,47,(613/1000),(277/500),0⟩ 15978922481189 Borcea.HighDrift.Light.Remaining299.n2241 (by decide +kernel)

theorem cell2242 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,26,(613/1000),(74/125),0⟩ 890883120939 Borcea.HighDrift.Light.Remaining299.n2242 (by decide +kernel)

theorem r2240 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/16) cell2241 cell2242 (by decide +kernel) (by decide +kernel)

theorem r2238 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/8) r2239 r2240 (by decide +kernel) (by decide +kernel)

theorem cell2244 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,22,(5897/10000),(513/1000),0⟩ 1093196106486 Borcea.HighDrift.Light.Remaining299.n2244 (by decide +kernel)

theorem cell2245 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,52,(5897/10000),(74/125),0⟩ 13306712272491 Borcea.HighDrift.Light.Remaining299.n2245 (by decide +kernel)

theorem r2243 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/8) cell2244 cell2245 (by decide +kernel) (by decide +kernel)

theorem r2237 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (51797/50000) r2238 r2243 (by decide +kernel) (by decide +kernel)

theorem r2236 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2237 Borcea.MediumShape.Band400.cell2246 (by decide +kernel) (by decide +kernel)

theorem r2202 : WindowCover (1/2) 399 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (25833/100000) r2203 (WindowCover.known r2236) (by decide +kernel) (by decide +kernel)

theorem r2176 : WindowCover (1/2) 399 ⟨⟨(69/80),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (97813/100000) r2177 r2202 (by decide +kernel) (by decide +kernel)

theorem r2251 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2893/5000) (by decide +kernel) (by decide +kernel)

theorem r2255 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (6203/10000) (by decide +kernel) (by decide +kernel)

theorem r2257 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(11/32)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (5981/10000) (by decide +kernel) (by decide +kernel)

theorem cell2259 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,91,(5981/10000),(2/5),0⟩ 270101924914279 Borcea.HighDrift.Light.Remaining299.n2259 (by decide +kernel)

theorem cell2260 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,46,(5981/10000),(2/5),0⟩ 13123778936308 Borcea.HighDrift.Light.Remaining299.n2260 (by decide +kernel)

theorem r2258 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2259 cell2260 (by decide +kernel) (by decide +kernel)

theorem r2256 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (11/32) r2257 r2258 (by decide +kernel) (by decide +kernel)

theorem r2254 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (115157/100000) r2255 r2256 (by decide +kernel) (by decide +kernel)

theorem cell2262 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,89,(3001/5000),(441/1000),0⟩ 249722435468202 Borcea.HighDrift.Light.Remaining299.n2262 (by decide +kernel)

end Borcea.MediumShape.Full299
