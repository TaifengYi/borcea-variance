import Borcea.EndpointMedium299.Prices13
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part12
import Borcea.EndpointMedium400.Part05

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem cell2264 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨16,12,(2893/5000),(441/1000),0⟩ 58302365239 Borcea.HighDrift.Light.Remaining299.n2264 (by decide +kernel)

theorem cell2266 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,46,(2893/5000),(441/1000),0⟩ 16754703163414 Borcea.HighDrift.Light.Remaining299.n2266 (by decide +kernel)

theorem cell2267 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨32,23,(2893/5000),(441/1000),0⟩ 848001581933 Borcea.HighDrift.Light.Remaining299.n2267 (by decide +kernel)

theorem r2265 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell2266 cell2267 (by decide +kernel) (by decide +kernel)

theorem r2263 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2264 r2265 (by decide +kernel) (by decide +kernel)

theorem r2261 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (115157/100000) cell2262 r2263 (by decide +kernel) (by decide +kernel)

theorem r2253 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2254 r2261 (by decide +kernel) (by decide +kernel)

theorem r2268 : WindowCover (1/2) 399 ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2252 : WindowCover (1/2) 399 ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2253) r2268 (by decide +kernel) (by decide +kernel)

theorem r2250 : WindowCover (1/2) 399 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (5/16) (WindowCover.known r2251) r2252 (by decide +kernel) (by decide +kernel)

theorem cell2273 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,44,(5677/10000),(513/1000),0⟩ 13447055687453 Borcea.HighDrift.Light.Remaining299.n2273 (by decide +kernel)

theorem cell2274 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,46,(5471/10000),(513/1000),0⟩ 13178794770562 Borcea.HighDrift.Light.Remaining299.n2274 (by decide +kernel)

theorem r2272 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (115157/100000) cell2273 cell2274 (by decide +kernel) (by decide +kernel)

theorem r2271 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2272 Borcea.MediumShape.Band400.cell2275 (by decide +kernel) (by decide +kernel)

theorem r2249 : WindowCover (1/2) 399 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (25833/100000) r2250 (WindowCover.known r2271) (by decide +kernel) (by decide +kernel)

theorem r2281 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (577/1000) (by decide +kernel) (by decide +kernel)

theorem cell2284 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ ⟨32,23,(577/1000),(2/5),0⟩ 748132246004 Borcea.HighDrift.Light.Remaining299.n2284 (by decide +kernel)

theorem cell2286 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,93,(5877/10000),(189/500),0⟩ 226356901082391 Borcea.HighDrift.Light.Remaining299.n2286 (by decide +kernel)

theorem cell2287 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,93,(577/1000),(2/5),0⟩ 221017953287211 Borcea.HighDrift.Light.Remaining299.n2287 (by decide +kernel)

theorem r2285 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2286 cell2287 (by decide +kernel) (by decide +kernel)

theorem r2283 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2284 r2285 (by decide +kernel) (by decide +kernel)

theorem cell2288 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,47,(577/1000),(2/5),0⟩ 13166271395185 Borcea.HighDrift.Light.Remaining299.n2288 (by decide +kernel)

theorem r2282 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2283 cell2288 (by decide +kernel) (by decide +kernel)

theorem r2280 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/16) r2281 r2282 (by decide +kernel) (by decide +kernel)

theorem cell2291 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ ⟨32,24,(1393/2500),(2/5),0⟩ 761443829981 Borcea.HighDrift.Light.Remaining299.n2291 (by decide +kernel)

theorem cell2293 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,95,(227/400),(189/500),0⟩ 228763828748978 Borcea.HighDrift.Light.Remaining299.n2293 (by decide +kernel)

theorem cell2294 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,95,(1393/2500),(2/5),0⟩ 224138272666907 Borcea.HighDrift.Light.Remaining299.n2294 (by decide +kernel)

theorem r2292 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2293 cell2294 (by decide +kernel) (by decide +kernel)

theorem r2290 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2291 r2292 (by decide +kernel) (by decide +kernel)

theorem cell2295 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,95,(1393/2500),(2/5),0⟩ 187440260321573 Borcea.HighDrift.Light.Remaining299.n2295 (by decide +kernel)

theorem r2289 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2290 cell2295 (by decide +kernel) (by decide +kernel)

theorem r2279 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (126719/100000) r2280 r2289 (by decide +kernel) (by decide +kernel)

theorem cell2298 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,23,(2791/5000),(441/1000),0⟩ 509449976355 Borcea.HighDrift.Light.Remaining299.n2298 (by decide +kernel)

theorem cell2300 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,93,(2791/5000),(441/1000),0⟩ 234586277697912 Borcea.HighDrift.Light.Remaining299.n2300 (by decide +kernel)

theorem cell2301 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨32,23,(2791/5000),(441/1000),0⟩ 813464978686 Borcea.HighDrift.Light.Remaining299.n2301 (by decide +kernel)

theorem r2299 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell2300 cell2301 (by decide +kernel) (by decide +kernel)

theorem r2297 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2298 r2299 (by decide +kernel) (by decide +kernel)

theorem cell2303 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,24,(539/1000),(441/1000),0⟩ 536870344712 Borcea.HighDrift.Light.Remaining299.n2303 (by decide +kernel)

theorem cell2305 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,95,(539/1000),(441/1000),0⟩ 228724923223158 Borcea.HighDrift.Light.Remaining299.n2305 (by decide +kernel)

theorem cell2306 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,48,(539/1000),(441/1000),0⟩ 10216278762450 Borcea.HighDrift.Light.Remaining299.n2306 (by decide +kernel)

theorem r2304 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell2305 cell2306 (by decide +kernel) (by decide +kernel)

theorem r2302 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2303 r2304 (by decide +kernel) (by decide +kernel)

theorem r2296 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (126719/100000) r2297 r2302 (by decide +kernel) (by decide +kernel)

theorem r2278 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2279 r2296 (by decide +kernel) (by decide +kernel)

theorem r2307 : WindowCover (1/2) 399 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2277 : WindowCover (1/2) 399 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2278) r2307 (by decide +kernel) (by decide +kernel)

theorem cell2314 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(5/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(5/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,84,(2547/5000),(117/250),0⟩ 217740557643076 Borcea.HighDrift.Light.Remaining299.n2314 (by decide +kernel)

end Borcea.MediumShape.Full299
