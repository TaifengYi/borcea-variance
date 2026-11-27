import Borcea.EndpointMedium299.Prices16
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part15
import Borcea.EndpointMedium400.Part06

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r2407 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) cell2408 cell2409 (by decide +kernel) (by decide +kernel)

theorem r2379 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2380 r2407 (by decide +kernel) (by decide +kernel)

theorem cell2414 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,56,(7213/10000),(113/200),-1⟩ 14776303810803 Borcea.HighDrift.Light.Remaining299.n2414 (by decide +kernel)

theorem cell2415 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨32,28,(7213/10000),(113/200),-1⟩ 795018790460 Borcea.HighDrift.Light.Remaining299.n2415 (by decide +kernel)

theorem r2413 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2414 cell2415 (by decide +kernel) (by decide +kernel)

theorem cell2416 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,112,(6943/10000),(113/200),-1⟩ 164415626128338 Borcea.HighDrift.Light.Remaining299.n2416 (by decide +kernel)

theorem r2412 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2876/3125) r2413 cell2416 (by decide +kernel) (by decide +kernel)

theorem cell2418 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,56,(3497/5000),(623/1000),-1⟩ 12100633999168 Borcea.HighDrift.Light.Remaining299.n2418 (by decide +kernel)

theorem cell2419 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,56,(6727/10000),(623/1000),-1⟩ 9059989269988 Borcea.HighDrift.Light.Remaining299.n2419 (by decide +kernel)

theorem r2417 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2876/3125) cell2418 cell2419 (by decide +kernel) (by decide +kernel)

theorem r2411 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2412 r2417 (by decide +kernel) (by decide +kernel)

theorem cell2420 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,56,(3189/5000),(29/40),-1⟩ 8928113257291 Borcea.HighDrift.Light.Remaining299.n2420 (by decide +kernel)

theorem r2410 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2411 cell2420 (by decide +kernel) (by decide +kernel)

theorem r2378 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r2379 r2410 (by decide +kernel) (by decide +kernel)

theorem r2421 : WindowCover (1/2) 399 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2377 : WindowCover (1/2) 399 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2378) r2421 (by decide +kernel) (by decide +kernel)

theorem cell2437 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,108,(1337/2000),(489/1000),0⟩ 226799476023486 Borcea.HighDrift.Light.Remaining299.n2437 (by decide +kernel)

theorem cell2438 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,57,(1337/2000),(129/250),-1⟩ 11946511423259 Borcea.HighDrift.Light.Remaining299.n2438 (by decide +kernel)

theorem r2436 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) cell2437 cell2438 (by decide +kernel) (by decide +kernel)

theorem cell2439 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,114,(3219/5000),(129/250),-1⟩ 182703276238699 Borcea.HighDrift.Light.Remaining299.n2439 (by decide +kernel)

theorem r2435 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (51797/50000) r2436 cell2439 (by decide +kernel) (by decide +kernel)

theorem cell2440 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,114,(3219/5000),(129/250),-1⟩ 163720232813144 Borcea.HighDrift.Light.Remaining299.n2440 (by decide +kernel)

theorem r2434 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2435 cell2440 (by decide +kernel) (by decide +kernel)

theorem cell2442 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,109,(6231/10000),(27/50),0⟩ 193713056555528 Borcea.HighDrift.Light.Remaining299.n2442 (by decide +kernel)

theorem cell2443 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,57,(6231/10000),(569/1000),-1⟩ 10328626505349 Borcea.HighDrift.Light.Remaining299.n2443 (by decide +kernel)

theorem r2441 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) cell2442 cell2443 (by decide +kernel) (by decide +kernel)

theorem r2433 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2434 r2441 (by decide +kernel) (by decide +kernel)

theorem cell2444 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,57,(5897/10000),(331/500),-1⟩ 10236642041454 Borcea.HighDrift.Light.Remaining299.n2444 (by decide +kernel)

theorem r2432 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2433 cell2444 (by decide +kernel) (by decide +kernel)

theorem r2445 : WindowCover (1/2) 399 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2431 : WindowCover (1/2) 399 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2432) r2445 (by decide +kernel) (by decide +kernel)

theorem cell2453 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,114,(3219/5000),(113/200),-1⟩ 138304396729277 Borcea.HighDrift.Light.Remaining299.n2453 (by decide +kernel)

theorem cell2454 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,57,(6231/10000),(623/1000),-1⟩ 7389476033152 Borcea.HighDrift.Light.Remaining299.n2454 (by decide +kernel)

theorem r2452 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2453 cell2454 (by decide +kernel) (by decide +kernel)

theorem r2451 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2452 Borcea.MediumShape.Band400.cell2455 (by decide +kernel) (by decide +kernel)

theorem r2450 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2451 Borcea.MediumShape.Band400.cell2456 (by decide +kernel) (by decide +kernel)

theorem r2430 : WindowCover (1/2) 399 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (5/8) r2431 (WindowCover.known r2450) (by decide +kernel) (by decide +kernel)

theorem r2376 : WindowCover (1/2) 399 ⟨⟨(69/80),(35/32)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (97813/100000) r2377 r2430 (by decide +kernel) (by decide +kernel)

theorem cell2463 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,29,(5981/10000),(129/250),-1⟩ 471503907825 Borcea.HighDrift.Light.Remaining299.n2463 (by decide +kernel)

theorem cell2465 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,115,(5981/10000),(129/250),-1⟩ 155922690136587 Borcea.HighDrift.Light.Remaining299.n2465 (by decide +kernel)

theorem cell2466 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,57,(5981/10000),(129/250),0⟩ 7432042825139 Borcea.HighDrift.Light.Remaining299.n2466 (by decide +kernel)

theorem r2464 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell2465 cell2466 (by decide +kernel) (by decide +kernel)

theorem r2462 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2463 r2464 (by decide +kernel) (by decide +kernel)

theorem cell2467 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,57,(2893/5000),(569/1000),0⟩ 8386056951396 Borcea.HighDrift.Light.Remaining299.n2467 (by decide +kernel)

theorem r2461 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2462 cell2467 (by decide +kernel) (by decide +kernel)

theorem cell2468 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨32,29,(5471/10000),(331/500),-1⟩ 533124049710 Borcea.HighDrift.Light.Remaining299.n2468 (by decide +kernel)

end Borcea.MediumShape.Full299
