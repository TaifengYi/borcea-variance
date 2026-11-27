import Borcea.EndpointMedium400.Prices06
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part05

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem cell2372 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,27,(539/1000),(509/1000),0⟩ 344584333471 Borcea.HighDrift.Light.Medium400.n2372 (by decide +kernel)

theorem r2372 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2372

theorem r2370 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2371 r2372 (by decide +kernel) (by decide +kernel)

theorem r2364 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (60469/50000) r2365 r2370 (by decide +kernel) (by decide +kernel)

theorem cell2373 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,27,(2547/5000),(74/125),0⟩ 351649537201 Borcea.HighDrift.Light.Medium400.n2373 (by decide +kernel)

theorem r2373 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2373

theorem r2363 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2364 r2373 (by decide +kernel) (by decide +kernel)

theorem r2317 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2363 (by decide +kernel) (by decide +kernel)

theorem r2247 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/8) r2248 r2317 (by decide +kernel) (by decide +kernel)

theorem r2175 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (35/32) r2176 r2247 (by decide +kernel) (by decide +kernel)

theorem r2173 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/4) r2174 r2175 (by decide +kernel) (by decide +kernel)

theorem cell2425 : Receipt ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,55,(7213/10000),(129/250),0⟩ 11364498033043 Borcea.HighDrift.Light.Medium400.n2425 (by decide +kernel)

theorem r2425 : DegreeReceipt 400 ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2425

theorem cell2426 : Receipt ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,56,(6943/10000),(129/250),-1⟩ 9792243194313 Borcea.HighDrift.Light.Medium400.n2426 (by decide +kernel)

theorem r2426 : DegreeReceipt 400 ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2426

theorem r2424 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (2876/3125) r2425 r2426 (by decide +kernel) (by decide +kernel)

theorem cell2427 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,56,(6727/10000),(569/1000),-1⟩ 10910935679571 Borcea.HighDrift.Light.Medium400.n2427 (by decide +kernel)

theorem r2427 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2427

theorem r2423 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2424 r2427 (by decide +kernel) (by decide +kernel)

theorem cell2428 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,112,(6727/10000),(623/1000),-1⟩ 133850248510249 Borcea.HighDrift.Light.Medium400.n2428 (by decide +kernel)

theorem r2428 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2428

theorem r2422 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/8) r2423 r2428 (by decide +kernel) (by decide +kernel)

theorem cell2429 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,56,(3189/5000),(29/40),-1⟩ 6988519290918 Borcea.HighDrift.Light.Medium400.n2429 (by decide +kernel)

theorem r2429 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2429

theorem r2421 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2422 r2429 (by decide +kernel) (by decide +kernel)

theorem r2377 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2421 (by decide +kernel) (by decide +kernel)

theorem cell2447 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,57,(3219/5000),(129/250),-1⟩ 8256903228009 Borcea.HighDrift.Light.Medium400.n2447 (by decide +kernel)

theorem r2447 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2447

theorem cell2448 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,29,(6231/10000),(569/1000),-1⟩ 494067721668 Borcea.HighDrift.Light.Medium400.n2448 (by decide +kernel)

theorem r2448 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2448

theorem r2446 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2447 r2448 (by decide +kernel) (by decide +kernel)

theorem cell2449 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨16,14,(5897/10000),(331/500),0⟩ 31163717759 Borcea.HighDrift.Light.Medium400.n2449 (by decide +kernel)

theorem r2449 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2449

theorem r2445 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2446 r2449 (by decide +kernel) (by decide +kernel)

theorem r2431 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2445 (by decide +kernel) (by decide +kernel)

theorem cell2455 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,57,(6231/10000),(623/1000),-1⟩ 5767547057744 Borcea.HighDrift.Light.Medium400.n2455 (by decide +kernel)

theorem r2455 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2455

theorem r2451 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2455 (by decide +kernel) (by decide +kernel)

theorem cell2456 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,29,(5897/10000),(29/40),-1⟩ 454484397300 Borcea.HighDrift.Light.Medium400.n2456 (by decide +kernel)

theorem r2456 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2456

theorem r2450 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2451 r2456 (by decide +kernel) (by decide +kernel)

theorem r2430 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/8) r2431 r2450 (by decide +kernel) (by decide +kernel)

theorem r2376 : DegreeReceipt 400 ⟨⟨(69/80),(35/32)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (97813/100000) r2377 r2430 (by decide +kernel) (by decide +kernel)

theorem cell2481 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,115,(2893/5000),(623/1000),-1⟩ 91603666195649 Borcea.HighDrift.Light.Medium400.n2481 (by decide +kernel)

theorem r2481 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2481

theorem cell2482 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,58,(539/1000),(623/1000),-1⟩ 4327344251934 Borcea.HighDrift.Light.Medium400.n2482 (by decide +kernel)

theorem r2482 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2482

theorem r2480 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (60469/50000) r2481 r2482 (by decide +kernel) (by decide +kernel)

theorem cell2483 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,29,(2547/5000),(29/40),-1⟩ 179162719237 Borcea.HighDrift.Light.Medium400.n2483 (by decide +kernel)

theorem r2483 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2483

theorem r2479 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2480 r2483 (by decide +kernel) (by decide +kernel)

theorem r2457 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2479 (by decide +kernel) (by decide +kernel)

theorem r2375 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (35/32) r2376 r2457 (by decide +kernel) (by decide +kernel)

theorem cell2492 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,28,(6727/10000),(673/1000),-1⟩ 491953395538 Borcea.HighDrift.Light.Medium400.n2492 (by decide +kernel)

theorem r2492 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2492

theorem r2488 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2492 (by decide +kernel) (by decide +kernel)

theorem cell2493 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,28,(3189/5000),(783/1000),-1⟩ 385940777920 Borcea.HighDrift.Light.Medium400.n2493 (by decide +kernel)

theorem r2493 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2493

theorem r2487 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2488 r2493 (by decide +kernel) (by decide +kernel)

theorem cell2497 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,29,(6231/10000),(673/1000),-1⟩ 299870866846 Borcea.HighDrift.Light.Medium400.n2497 (by decide +kernel)

theorem r2497 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2497

theorem r2495 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2497 (by decide +kernel) (by decide +kernel)

theorem cell2498 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,29,(5897/10000),(783/1000),-1⟩ 217215616774 Borcea.HighDrift.Light.Medium400.n2498 (by decide +kernel)

theorem r2498 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2498

theorem r2494 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2495 r2498 (by decide +kernel) (by decide +kernel)

theorem r2486 : DegreeReceipt 400 ⟨⟨(69/80),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (97813/100000) r2487 r2494 (by decide +kernel) (by decide +kernel)

theorem cell2501 : Receipt ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,29,(2547/5000),(783/1000),-1⟩ 197044623178 Borcea.HighDrift.Light.Medium400.n2501 (by decide +kernel)

theorem r2501 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2501

end Borcea.MediumShape.Band400
