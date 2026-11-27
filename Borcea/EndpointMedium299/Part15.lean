import Borcea.EndpointMedium299.Prices15
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part14

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r2353 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r2354 cell2357 (by decide +kernel) (by decide +kernel)

theorem cell2358 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨128,108,(1393/2500),(461/1000),0⟩ 149615779700161 Borcea.HighDrift.Light.Remaining299.n2358 (by decide +kernel)

theorem r2352 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .second (7/16) r2353 cell2358 (by decide +kernel) (by decide +kernel)

theorem cell2360 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨64,51,(539/1000),(119/250),0⟩ 10290053335873 Borcea.HighDrift.Light.Remaining299.n2360 (by decide +kernel)

theorem cell2361 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨32,27,(539/1000),(509/1000),0⟩ 531094602508 Borcea.HighDrift.Light.Remaining299.n2361 (by decide +kernel)

theorem r2359 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .second (7/16) cell2360 cell2361 (by decide +kernel) (by decide +kernel)

theorem r2351 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2352 r2359 (by decide +kernel) (by decide +kernel)

theorem r2349 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2350 r2351 (by decide +kernel) (by decide +kernel)

theorem cell2362 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,27,(2547/5000),(74/125),0⟩ 497718179626 Borcea.HighDrift.Light.Remaining299.n2362 (by decide +kernel)

theorem r2348 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2349 cell2362 (by decide +kernel) (by decide +kernel)

theorem r2318 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (60469/50000) r2319 r2348 (by decide +kernel) (by decide +kernel)

theorem r2363 : WindowCover (1/2) 399 ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2317 : WindowCover (1/2) 399 ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2318) r2363 (by decide +kernel) (by decide +kernel)

theorem r2247 : WindowCover (1/2) 399 ⟨⟨(35/32),(53/40)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/8) r2248 r2317 (by decide +kernel) (by decide +kernel)

theorem r2175 : WindowCover (1/2) 399 ⟨⟨(69/80),(53/40)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (35/32) r2176 r2247 (by decide +kernel) (by decide +kernel)

theorem r2173 : WindowCover (1/2) 399 ⟨⟨(69/80),(53/40)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (1/4) (WindowCover.known r2174) r2175 (by decide +kernel) (by decide +kernel)

theorem cell2385 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,53,(7337/10000),(231/500),0⟩ 19008993748715 Borcea.HighDrift.Light.Remaining299.n2385 (by decide +kernel)

theorem cell2386 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,52,(7213/10000),(489/1000),0⟩ 18669912113832 Borcea.HighDrift.Light.Remaining299.n2386 (by decide +kernel)

theorem r2384 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2385 cell2386 (by decide +kernel) (by decide +kernel)

theorem cell2387 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,52,(7213/10000),(489/1000),0⟩ 15506222526656 Borcea.HighDrift.Light.Remaining299.n2387 (by decide +kernel)

theorem r2383 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2384 cell2387 (by decide +kernel) (by decide +kernel)

theorem cell2389 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,104,(3497/5000),(27/50),0⟩ 288216840242454 Borcea.HighDrift.Light.Remaining299.n2389 (by decide +kernel)

theorem cell2390 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,52,(3497/5000),(27/50),0⟩ 13418470576055 Borcea.HighDrift.Light.Remaining299.n2390 (by decide +kernel)

theorem r2388 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2389 cell2390 (by decide +kernel) (by decide +kernel)

theorem r2382 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2383 r2388 (by decide +kernel) (by decide +kernel)

theorem cell2394 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ ⟨32,27,(6943/10000),(489/1000),0⟩ 998588137974 Borcea.HighDrift.Light.Remaining299.n2394 (by decide +kernel)

theorem cell2395 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,107,(6943/10000),(489/1000),0⟩ 276069046171825 Borcea.HighDrift.Light.Remaining299.n2395 (by decide +kernel)

theorem r2393 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2394 cell2395 (by decide +kernel) (by decide +kernel)

theorem cell2396 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,53,(6943/10000),(489/1000),0⟩ 13514515142334 Borcea.HighDrift.Light.Remaining299.n2396 (by decide +kernel)

theorem r2392 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2393 cell2396 (by decide +kernel) (by decide +kernel)

theorem cell2397 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,106,(6727/10000),(27/50),0⟩ 225132990047540 Borcea.HighDrift.Light.Remaining299.n2397 (by decide +kernel)

theorem r2391 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2392 cell2397 (by decide +kernel) (by decide +kernel)

theorem r2381 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2876/3125) r2382 r2391 (by decide +kernel) (by decide +kernel)

theorem cell2401 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,111,(7213/10000),(129/250),-1⟩ 272427706324550 Borcea.HighDrift.Light.Remaining299.n2401 (by decide +kernel)

theorem cell2402 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,55,(7213/10000),(129/250),0⟩ 13003029865880 Borcea.HighDrift.Light.Remaining299.n2402 (by decide +kernel)

theorem r2400 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2401 cell2402 (by decide +kernel) (by decide +kernel)

theorem cell2403 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,110,(3497/5000),(569/1000),0⟩ 223789859142249 Borcea.HighDrift.Light.Remaining299.n2403 (by decide +kernel)

theorem r2399 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2400 cell2403 (by decide +kernel) (by decide +kernel)

theorem cell2405 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,112,(6943/10000),(129/250),-1⟩ 213984336512712 Borcea.HighDrift.Light.Remaining299.n2405 (by decide +kernel)

theorem cell2406 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,56,(6727/10000),(569/1000),-1⟩ 12444540217448 Borcea.HighDrift.Light.Remaining299.n2406 (by decide +kernel)

theorem r2404 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2405 cell2406 (by decide +kernel) (by decide +kernel)

theorem r2398 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2876/3125) r2399 r2404 (by decide +kernel) (by decide +kernel)

theorem r2380 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) r2381 r2398 (by decide +kernel) (by decide +kernel)

theorem cell2408 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,106,(3189/5000),(157/250),0⟩ 226724920628350 Borcea.HighDrift.Light.Remaining299.n2408 (by decide +kernel)

theorem cell2409 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,56,(3189/5000),(331/500),-1⟩ 13111639978119 Borcea.HighDrift.Light.Remaining299.n2409 (by decide +kernel)

end Borcea.MediumShape.Full299
