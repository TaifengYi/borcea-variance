import Borcea.EndpointMedium299.Prices17
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part16
import Borcea.EndpointMedium400.Part06
import Borcea.EndpointMedium400.Part07

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r2460 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2461 cell2468 (by decide +kernel) (by decide +kernel)

theorem cell2470 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,115,(2893/5000),(623/1000),-1⟩ 109829989541532 Borcea.HighDrift.Light.Remaining299.n2470 (by decide +kernel)

theorem cell2471 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,29,(5471/10000),(29/40),-1⟩ 208481430678 Borcea.HighDrift.Light.Remaining299.n2471 (by decide +kernel)

theorem r2469 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) cell2470 cell2471 (by decide +kernel) (by decide +kernel)

theorem r2459 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r2460 r2469 (by decide +kernel) (by decide +kernel)

theorem cell2475 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,116,(1393/2500),(129/250),-1⟩ 112807850501262 Borcea.HighDrift.Light.Remaining299.n2475 (by decide +kernel)

theorem cell2476 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,29,(539/1000),(569/1000),-1⟩ 435829743546 Borcea.HighDrift.Light.Remaining299.n2476 (by decide +kernel)

theorem r2474 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2475 cell2476 (by decide +kernel) (by decide +kernel)

theorem cell2477 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,58,(539/1000),(623/1000),-1⟩ 5248935108287 Borcea.HighDrift.Light.Remaining299.n2477 (by decide +kernel)

theorem r2473 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r2474 cell2477 (by decide +kernel) (by decide +kernel)

theorem cell2478 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,29,(2547/5000),(29/40),-1⟩ 261010863631 Borcea.HighDrift.Light.Remaining299.n2478 (by decide +kernel)

theorem r2472 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2473 cell2478 (by decide +kernel) (by decide +kernel)

theorem r2458 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (60469/50000) r2459 r2472 (by decide +kernel) (by decide +kernel)

theorem r2479 : WindowCover (1/2) 399 ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2457 : WindowCover (1/2) 399 ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2458) r2479 (by decide +kernel) (by decide +kernel)

theorem r2375 : WindowCover (1/2) 399 ⟨⟨(69/80),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (35/32) r2376 r2457 (by decide +kernel) (by decide +kernel)

theorem cell2490 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,112,(6943/10000),(61/100),-1⟩ 144191369214666 Borcea.HighDrift.Light.Remaining299.n2490 (by decide +kernel)

theorem cell2491 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,56,(6727/10000),(673/1000),-1⟩ 7748009570777 Borcea.HighDrift.Light.Remaining299.n2491 (by decide +kernel)

theorem r2489 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2490 cell2491 (by decide +kernel) (by decide +kernel)

theorem r2488 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2489 Borcea.MediumShape.Band400.cell2492 (by decide +kernel) (by decide +kernel)

theorem r2487 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2488 Borcea.MediumShape.Band400.cell2493 (by decide +kernel) (by decide +kernel)

theorem cell2496 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,57,(6231/10000),(673/1000),-1⟩ 7636558692160 Borcea.HighDrift.Light.Remaining299.n2496 (by decide +kernel)

theorem r2495 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 cell2496 Borcea.MediumShape.Band400.cell2497 (by decide +kernel) (by decide +kernel)

theorem r2494 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2495 Borcea.MediumShape.Band400.cell2498 (by decide +kernel) (by decide +kernel)

theorem r2486 : Receipt ⟨⟨(69/80),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (97813/100000) r2487 r2494 (by decide +kernel) (by decide +kernel)

theorem cell2500 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,116,(2547/5000),(783/1000),-1⟩ 79908399222075 Borcea.HighDrift.Light.Remaining299.n2500 (by decide +kernel)

theorem r2499 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 cell2500 Borcea.MediumShape.Band400.cell2501 (by decide +kernel) (by decide +kernel)

theorem r2485 : Receipt ⟨⟨(69/80),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (35/32) r2486 r2499 (by decide +kernel) (by decide +kernel)

theorem cell2506 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,127,(6727/10000),(719/1000),64⟩ 119511787277735 Borcea.HighDrift.Light.Remaining299.n2506 (by decide +kernel)

theorem r2505 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 cell2506 Borcea.MediumShape.Band400.cell2507 (by decide +kernel) (by decide +kernel)

theorem r2504 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2505 Borcea.MediumShape.Band400.cell2508 (by decide +kernel) (by decide +kernel)

theorem r2511 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) Borcea.MediumShape.Band400.cell2512 Borcea.MediumShape.Band400.cell2513 (by decide +kernel) (by decide +kernel)

theorem r2509 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (51797/50000) Borcea.MediumShape.Band400.cell2510 r2511 (by decide +kernel) (by decide +kernel)

theorem r2503 : Receipt ⟨⟨(69/80),(35/32)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (97813/100000) r2504 r2509 (by decide +kernel) (by decide +kernel)

theorem cell2518 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,123,(5471/10000),(837/1000),96⟩ 61893429060611 Borcea.HighDrift.Light.Remaining299.n2518 (by decide +kernel)

theorem cell2519 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,62,(2547/5000),(837/1000),128⟩ 4397369444601 Borcea.HighDrift.Light.Remaining299.n2519 (by decide +kernel)

theorem r2517 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (60469/50000) cell2518 cell2519 (by decide +kernel) (by decide +kernel)

theorem r2516 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2517 Borcea.MediumShape.Band400.cell2520 (by decide +kernel) (by decide +kernel)

theorem r2514 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) Borcea.MediumShape.Band400.cell2515 r2516 (by decide +kernel) (by decide +kernel)

theorem r2502 : Receipt ⟨⟨(69/80),(53/40)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (35/32) r2503 r2514 (by decide +kernel) (by decide +kernel)

theorem r2484 : Receipt ⟨⟨(69/80),(53/40)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r2485 r2502 (by decide +kernel) (by decide +kernel)

theorem r2374 : WindowCover (1/2) 399 ⟨⟨(69/80),(53/40)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/4) r2375 (WindowCover.known r2484) (by decide +kernel) (by decide +kernel)

theorem r2172 : WindowCover (1/2) 399 ⟨⟨(69/80),(53/40)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (1/2) r2173 r2374 (by decide +kernel) (by decide +kernel)

theorem r2 : WindowCover (1/2) 399 ⟨⟨(2/5),(53/40)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (69/80) r3 r2172 (by decide +kernel) (by decide +kernel)

theorem r2525 : Receipt ⟨⟨(53/40),(143/80)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (991/2500) (by decide +kernel) (by decide +kernel)

theorem r2528 : Receipt ⟨⟨(53/40),(249/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (279/625) (by decide +kernel) (by decide +kernel)

theorem r2531 : Receipt ⟨⟨(53/40),(72031/50000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (5037/10000) (by decide +kernel) (by decide +kernel)

theorem r2533 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1181/2500) (by decide +kernel) (by decide +kernel)

theorem r2537 : Receipt ⟨⟨(72031/50000),(37461/25000)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (5041/10000) (by decide +kernel) (by decide +kernel)

theorem r2539 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(7/32),(11719/50000)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4883/10000) (by decide +kernel) (by decide +kernel)

theorem cell2541 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,20,(4883/10000),(163/500),0⟩ 690345476467 Borcea.HighDrift.Light.Remaining299.n2541 (by decide +kernel)

theorem cell2544 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,80,(4973/10000),(77/250),0⟩ 241500644679529 Borcea.HighDrift.Light.Remaining299.n2544 (by decide +kernel)

theorem cell2545 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,80,(4883/10000),(163/500),0⟩ 229174890872670 Borcea.HighDrift.Light.Remaining299.n2545 (by decide +kernel)

theorem r2543 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2544 cell2545 (by decide +kernel) (by decide +kernel)

theorem cell2546 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨128,80,(4883/10000),(163/500),0⟩ 199115456087250 Borcea.HighDrift.Light.Remaining299.n2546 (by decide +kernel)

theorem r2542 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r2543 cell2546 (by decide +kernel) (by decide +kernel)

theorem r2540 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2541 r2542 (by decide +kernel) (by decide +kernel)

theorem r2538 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (11719/50000) r2539 r2540 (by decide +kernel) (by decide +kernel)

theorem r2536 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (37461/25000) r2537 r2538 (by decide +kernel) (by decide +kernel)

theorem cell2548 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,20,(1181/2500),(9/25),0⟩ 560599061629 Borcea.HighDrift.Light.Remaining299.n2548 (by decide +kernel)

theorem cell2551 : Receipt ⟨⟨(72031/50000),(37461/25000)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(37461/25000)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,39,(1219/2500),(9/25),0⟩ 14025759500238 Borcea.HighDrift.Light.Remaining299.n2551 (by decide +kernel)

theorem cell2552 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(37461/25000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,40,(1181/2500),(9/25),0⟩ 13938407839625 Borcea.HighDrift.Light.Remaining299.n2552 (by decide +kernel)

end Borcea.MediumShape.Full299
