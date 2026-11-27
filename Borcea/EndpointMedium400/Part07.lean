import Borcea.EndpointMedium400.Prices07
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part06
import Borcea.EndpointMediumReplay.M092Numbers

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem r2499 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2501 (by decide +kernel) (by decide +kernel)

theorem r2485 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (35/32) r2486 r2499 (by decide +kernel) (by decide +kernel)

theorem cell2507 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,31,(6727/10000),(719/1000),128⟩ 334701916473 Borcea.HighDrift.Light.Medium400.n2507 (by decide +kernel)

theorem r2507 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2507

theorem r2505 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2507 (by decide +kernel) (by decide +kernel)

theorem cell2508 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,63,(3189/5000),(837/1000),64⟩ 5051999752318 Borcea.HighDrift.Light.Medium400.n2508 (by decide +kernel)

theorem r2508 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2508

theorem r2504 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2505 r2508 (by decide +kernel) (by decide +kernel)

theorem cell2510 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,125,(613/1000),(837/1000),64⟩ 92932352746067 Borcea.HighDrift.Light.Medium400.n2510 (by decide +kernel)

theorem r2510 : DegreeReceipt 400 ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2510

theorem cell2512 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,59,(5897/10000),(811/1000),-1⟩ 4696673651944 Borcea.HighDrift.Light.Medium400.n2512 (by decide +kernel)

theorem r2512 : DegreeReceipt 400 ⟨⟨(51797/50000),(35/32)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2512

theorem cell2513 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,123,(5897/10000),(837/1000),96⟩ 72719853639418 Borcea.HighDrift.Light.Medium400.n2513 (by decide +kernel)

theorem r2513 : DegreeReceipt 400 ⟨⟨(51797/50000),(35/32)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2513

theorem r2511 : DegreeReceipt 400 ⟨⟨(51797/50000),(35/32)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r2512 r2513 (by decide +kernel) (by decide +kernel)

theorem r2509 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (51797/50000) r2510 r2511 (by decide +kernel) (by decide +kernel)

theorem r2503 : DegreeReceipt 400 ⟨⟨(69/80),(35/32)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (97813/100000) r2504 r2509 (by decide +kernel) (by decide +kernel)

theorem cell2515 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(53/40)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,59,(2547/5000),(811/1000),-1⟩ 3723363920680 Borcea.HighDrift.Light.Medium400.n2515 (by decide +kernel)

theorem r2515 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2515

theorem cell2520 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,62,(2547/5000),(837/1000),128⟩ 2994920370691 Borcea.HighDrift.Light.Medium400.n2520 (by decide +kernel)

theorem r2520 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2520

theorem r2516 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2520 (by decide +kernel) (by decide +kernel)

theorem r2514 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r2515 r2516 (by decide +kernel) (by decide +kernel)

theorem r2502 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (35/32) r2503 r2514 (by decide +kernel) (by decide +kernel)

theorem r2484 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/8) r2485 r2502 (by decide +kernel) (by decide +kernel)

theorem r2374 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/4) r2375 r2484 (by decide +kernel) (by decide +kernel)

theorem r2172 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/2) r2173 r2374 (by decide +kernel) (by decide +kernel)

theorem r2 : DegreeReceipt 400 ⟨⟨(2/5),(53/40)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (69/80) r3 r2172 (by decide +kernel) (by decide +kernel)

theorem r2525 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (991/2500) (by decide +kernel) (by decide +kernel))

theorem r2528 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (279/625) (by decide +kernel) (by decide +kernel))

theorem r2531 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (5037/10000) (by decide +kernel) (by decide +kernel))

theorem r2533 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (1181/2500) (by decide +kernel) (by decide +kernel))

theorem cell2555 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,79,(4883/10000),(163/500),0⟩ 173767894916657 Borcea.HighDrift.Light.Medium400.n2555 (by decide +kernel)

theorem r2555 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2555

theorem cell2556 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,20,(1181/2500),(9/25),0⟩ 592981146542 Borcea.HighDrift.Light.Medium400.n2556 (by decide +kernel)

theorem r2556 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2556

theorem r2554 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2555 r2556 (by decide +kernel) (by decide +kernel)

theorem r2534 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2554 (by decide +kernel) (by decide +kernel)

theorem r2532 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/32) r2533 r2534 (by decide +kernel) (by decide +kernel)

theorem r2530 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (72031/50000) r2531 r2532 (by decide +kernel) (by decide +kernel)

theorem cell2558 : Receipt ⟨⟨(53/40),(72031/50000)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(72031/50000)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,37,(119/250),(419/1000),0⟩ 12202305310870 Borcea.HighDrift.Light.Medium400.n2558 (by decide +kernel)

theorem r2558 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2558

theorem cell2561 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨16,10,(279/625),(419/1000),0⟩ 40590739407 Borcea.HighDrift.Light.Medium400.n2561 (by decide +kernel)

theorem r2561 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2561

theorem r2559 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2561 (by decide +kernel) (by decide +kernel)

theorem r2557 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (72031/50000) r2558 r2559 (by decide +kernel) (by decide +kernel)

theorem r2529 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2530 r2557 (by decide +kernel) (by decide +kernel)

theorem r2527 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/16) r2528 r2529 (by decide +kernel) (by decide +kernel)

theorem r2564 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (991/2500) (by decide +kernel) (by decide +kernel))

theorem r2567 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (2167/5000) (by decide +kernel) (by decide +kernel))

theorem r2569 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (889/2000) (by decide +kernel) (by decide +kernel))

theorem r2571 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(5/32),(4297/25000)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (2097/5000) (by decide +kernel) (by decide +kernel))

theorem cell2574 : Receipt ⟨⟨(41797/25000),(143/80)⟩,⟨(4297/25000),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(143/80)⟩,⟨(4297/25000),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,17,(2097/5000),(39/125),0⟩ 495206206088 Borcea.HighDrift.Light.Medium400.n2574 (by decide +kernel)

theorem r2574 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(4297/25000),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2574

theorem r2572 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(4297/25000),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2574 (by decide +kernel) (by decide +kernel)

theorem r2570 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (4297/25000) r2571 r2572 (by decide +kernel) (by decide +kernel)

theorem r2568 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (41797/25000) r2569 r2570 (by decide +kernel) (by decide +kernel)

theorem r2566 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2567 r2568 (by decide +kernel) (by decide +kernel)

theorem cell2576 : Receipt ⟨⟨(249/160),(41797/25000)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(41797/25000)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,16,(21/50),(363/1000),0⟩ 567767608234 Borcea.HighDrift.Light.Medium400.n2576 (by decide +kernel)

theorem r2576 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2576

theorem cell2577 : Receipt ⟨⟨(41797/25000),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,17,(991/2500),(363/1000),0⟩ 621329861133 Borcea.HighDrift.Light.Medium400.n2577 (by decide +kernel)

theorem r2577 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2577

theorem r2575 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (41797/25000) r2576 r2577 (by decide +kernel) (by decide +kernel)

theorem r2565 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2566 r2575 (by decide +kernel) (by decide +kernel)

theorem r2563 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/32) r2564 r2565 (by decide +kernel) (by decide +kernel)

theorem cell2686 : Receipt ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,21,(2297/5000),(163/500),0⟩ 391615885738 HighDrift.Light.Medium299.n2686 (by decide +kernel)

theorem r2686 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell2686

theorem cell2688 : Receipt ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,84,(4677/10000),(77/250),0⟩ 147792371576360 HighDrift.Light.Medium299.n2688 (by decide +kernel)

theorem r2688 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2688

theorem cell2689 : Receipt ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,42,(2297/5000),(163/500),0⟩ 8734084028635 HighDrift.Light.Medium299.n2689 (by decide +kernel)

theorem r2689 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2689

theorem r2687 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r2688 r2689 (by decide +kernel) (by decide +kernel)

theorem r2685 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r2686 r2687 (by decide +kernel) (by decide +kernel)

theorem cell2690 : Receipt ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,21,(889/2000),(9/25),0⟩ 576644939994 HighDrift.Light.Medium299.n2690 (by decide +kernel)

theorem r2690 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2690

theorem r2684 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2685 r2690 (by decide +kernel) (by decide +kernel)

theorem cell2692 : Receipt ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,22,(2097/5000),(9/25),0⟩ 414922261757 HighDrift.Light.Medium299.n2692 (by decide +kernel)

theorem r2692 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell2692

theorem cell2697 : Receipt ⟨⟨(41797/25000),(172969/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(172969/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,39,(4541/10000),(36/125),0⟩ 8914353266292 HighDrift.Light.Medium299.n2697 (by decide +kernel)

theorem r2697 : DegreeReceipt 400 ⟨⟨(41797/25000),(172969/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2697

theorem cell2698 : Receipt ⟨⟨(172969/100000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(172969/100000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,40,(4413/10000),(36/125),0⟩ 9105421022527 HighDrift.Light.Medium299.n2698 (by decide +kernel)

theorem r2698 : DegreeReceipt 400 ⟨⟨(172969/100000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2698

theorem r2696 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (172969/100000) r2697 r2698 (by decide +kernel) (by decide +kernel)

theorem cell2699 : Receipt ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,40,(2167/5000),(61/200),0⟩ 8452827530263 HighDrift.Light.Medium299.n2699 (by decide +kernel)

theorem r2699 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2699

theorem r2695 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r2696 r2699 (by decide +kernel) (by decide +kernel)

theorem cell2700 : Receipt ⟨⟨(41797/25000),(143/80)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(143/80)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,44,(2167/5000),(163/500),0⟩ 8167117281112 HighDrift.Light.Medium299.n2700 (by decide +kernel)

theorem r2700 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2700

theorem r2694 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .second (7/32) r2695 r2700 (by decide +kernel) (by decide +kernel)

theorem cell2701 : Receipt ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨32,22,(2097/5000),(9/25),0⟩ 465613653270 HighDrift.Light.Medium299.n2701 (by decide +kernel)

theorem r2701 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2701

theorem r2693 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2694 r2701 (by decide +kernel) (by decide +kernel)

theorem r2691 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r2692 r2693 (by decide +kernel) (by decide +kernel)

theorem r2683 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (41797/25000) r2684 r2691 (by decide +kernel) (by decide +kernel)

theorem cell2702 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,22,(991/2500),(419/1000),0⟩ 361507602858 HighDrift.Light.Medium299.n2702 (by decide +kernel)

theorem r2702 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2702

theorem r2682 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2683 r2702 (by decide +kernel) (by decide +kernel)

theorem r2578 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2682 (by decide +kernel) (by decide +kernel)

theorem r2562 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/16) r2563 r2578 (by decide +kernel) (by decide +kernel)

theorem r2526 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (249/160) r2527 r2562 (by decide +kernel) (by decide +kernel)

theorem r2524 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/8) r2525 r2526 (by decide +kernel) (by decide +kernel)

theorem r2705 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (3561/10000) (by decide +kernel) (by decide +kernel))

theorem r2707 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨0,(1/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (323/1000) (by decide +kernel) (by decide +kernel))

theorem r2709 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/16),(3/32)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (323/1000) (by decide +kernel) (by decide +kernel))

theorem r2712 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (1791/5000) (by decide +kernel) (by decide +kernel))

theorem r2714 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(3/32),(5469/50000)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (683/2000) (by decide +kernel) (by decide +kernel))

theorem r2717 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (897/2500) (by decide +kernel) (by decide +kernel))

theorem cell2718 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,57,(1763/5000),(231/1000),0⟩ 145106128806292 Borcea.HighDrift.Light.Medium400.n2718 (by decide +kernel)

theorem r2718 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2718

theorem r2716 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(1/6),(17/80)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r2717 r2718 (by decide +kernel) (by decide +kernel)

theorem cell2719 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,29,(683/2000),(51/200),0⟩ 8117040323397 Borcea.HighDrift.Light.Medium400.n2719 (by decide +kernel)

theorem r2719 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2719

theorem r2715 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2716 r2719 (by decide +kernel) (by decide +kernel)

theorem r2713 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5469/50000) r2714 r2715 (by decide +kernel) (by decide +kernel)

theorem r2711 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (106719/50000) r2712 r2713 (by decide +kernel) (by decide +kernel)

theorem cell2720 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,15,(323/1000),(37/125),0⟩ 562670605824 Borcea.HighDrift.Light.Medium400.n2720 (by decide +kernel)

theorem r2720 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2720

theorem r2710 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2711 r2720 (by decide +kernel) (by decide +kernel)

theorem r2708 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/16),(1/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/32) r2709 r2710 (by decide +kernel) (by decide +kernel)

theorem r2706 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/16) r2707 r2708 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band400
