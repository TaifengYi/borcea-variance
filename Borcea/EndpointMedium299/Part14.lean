import Borcea.EndpointMedium299.Prices14
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part13
import Borcea.EndpointMedium400.Part05

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem cell2315 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(5/16),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(5/16),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,24,(2547/5000),(513/1000),0⟩ 769825291235 Borcea.HighDrift.Light.Remaining299.n2315 (by decide +kernel)

theorem r2313 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/16) cell2314 cell2315 (by decide +kernel) (by decide +kernel)

theorem r2312 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2313 Borcea.MediumShape.Band400.cell2316 (by decide +kernel) (by decide +kernel)

theorem r2276 : WindowCover (1/2) 399 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (25833/100000) r2277 (WindowCover.known r2312) (by decide +kernel) (by decide +kernel)

theorem r2248 : WindowCover (1/2) 399 ⟨⟨(35/32),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (60469/50000) r2249 r2276 (by decide +kernel) (by decide +kernel)

theorem cell2322 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨64,50,(2893/5000),(119/250),0⟩ 12449246295241 Borcea.HighDrift.Light.Remaining299.n2322 (by decide +kernel)

theorem cell2327 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,49,(6317/10000),(51/125),0⟩ 16106651715913 Borcea.HighDrift.Light.Remaining299.n2327 (by decide +kernel)

theorem cell2328 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,49,(6203/10000),(54/125),0⟩ 15846985535531 Borcea.HighDrift.Light.Remaining299.n2328 (by decide +kernel)

theorem r2326 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2327 cell2328 (by decide +kernel) (by decide +kernel)

theorem cell2329 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,49,(6203/10000),(54/125),0⟩ 13283170344660 Borcea.HighDrift.Light.Remaining299.n2329 (by decide +kernel)

theorem r2325 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r2326 cell2329 (by decide +kernel) (by decide +kernel)

theorem cell2332 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,100,(6091/10000),(51/125),0⟩ 222354226545591 Borcea.HighDrift.Light.Remaining299.n2332 (by decide +kernel)

theorem cell2333 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,50,(5981/10000),(54/125),0⟩ 14060148249436 Borcea.HighDrift.Light.Remaining299.n2333 (by decide +kernel)

theorem r2331 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2332 cell2333 (by decide +kernel) (by decide +kernel)

theorem cell2334 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,50,(5981/10000),(54/125),0⟩ 11800820703545 Borcea.HighDrift.Light.Remaining299.n2334 (by decide +kernel)

theorem r2330 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r2331 cell2334 (by decide +kernel) (by decide +kernel)

theorem r2324 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (115157/100000) r2325 r2330 (by decide +kernel) (by decide +kernel)

theorem cell2337 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,49,(3001/5000),(119/250),0⟩ 16078325906334 Borcea.HighDrift.Light.Remaining299.n2337 (by decide +kernel)

theorem cell2338 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,50,(2893/5000),(119/250),0⟩ 12695370222454 Borcea.HighDrift.Light.Remaining299.n2338 (by decide +kernel)

theorem r2336 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (115157/100000) cell2337 cell2338 (by decide +kernel) (by decide +kernel)

theorem cell2339 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,50,(2893/5000),(119/250),0⟩ 10885282368240 Borcea.HighDrift.Light.Remaining299.n2339 (by decide +kernel)

theorem r2335 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r2336 cell2339 (by decide +kernel) (by decide +kernel)

theorem r2323 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2324 r2335 (by decide +kernel) (by decide +kernel)

theorem r2321 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2322 r2323 (by decide +kernel) (by decide +kernel)

theorem cell2343 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,105,(6203/10000),(461/1000),0⟩ 205422374505492 Borcea.HighDrift.Light.Remaining299.n2343 (by decide +kernel)

theorem cell2344 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,53,(5981/10000),(461/1000),0⟩ 12053301993452 Borcea.HighDrift.Light.Remaining299.n2344 (by decide +kernel)

theorem r2342 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (115157/100000) cell2343 cell2344 (by decide +kernel) (by decide +kernel)

theorem cell2345 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,53,(5981/10000),(461/1000),0⟩ 10498403438870 Borcea.HighDrift.Light.Remaining299.n2345 (by decide +kernel)

theorem r2341 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2342 cell2345 (by decide +kernel) (by decide +kernel)

theorem cell2346 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,106,(2893/5000),(509/1000),0⟩ 161778185319816 Borcea.HighDrift.Light.Remaining299.n2346 (by decide +kernel)

theorem r2340 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2341 cell2346 (by decide +kernel) (by decide +kernel)

theorem r2320 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/16) r2321 r2340 (by decide +kernel) (by decide +kernel)

theorem cell2347 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,53,(5471/10000),(74/125),0⟩ 10566861143532 Borcea.HighDrift.Light.Remaining299.n2347 (by decide +kernel)

theorem r2319 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2320 cell2347 (by decide +kernel) (by decide +kernel)

theorem cell2350 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨64,54,(539/1000),(509/1000),0⟩ 8296633285165 Borcea.HighDrift.Light.Remaining299.n2350 (by decide +kernel)

theorem cell2355 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,101,(577/1000),(54/125),0⟩ 206401013903330 Borcea.HighDrift.Light.Remaining299.n2355 (by decide +kernel)

theorem cell2356 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,103,(1393/2500),(54/125),0⟩ 174587311981711 Borcea.HighDrift.Light.Remaining299.n2356 (by decide +kernel)

theorem r2354 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (126719/100000) cell2355 cell2356 (by decide +kernel) (by decide +kernel)

theorem cell2357 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,51,(1393/2500),(54/125),0⟩ 10549359416304 Borcea.HighDrift.Light.Remaining299.n2357 (by decide +kernel)

end Borcea.MediumShape.Full299
