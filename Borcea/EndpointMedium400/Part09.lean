import Borcea.EndpointMedium400.Prices09
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part08

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem r2703 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/8) r2704 r2721 (by decide +kernel) (by decide +kernel)

theorem r2523 : DegreeReceipt 400 ⟨⟨(53/40),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (143/80) r2524 r2703 (by decide +kernel) (by decide +kernel)

theorem cell3408 : Receipt ⟨⟨(53/40),(138281/100000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(138281/100000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,44,(1077/2000),(73/200),0⟩ 9635682341976 Borcea.HighDrift.Light.Medium400.n3408 (by decide +kernel)

theorem r3408 : DegreeReceipt 400 ⟨⟨(53/40),(138281/100000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3408

theorem cell3409 : Receipt ⟨⟨(138281/100000),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(138281/100000),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,45,(651/1250),(73/200),0⟩ 9794407658525 Borcea.HighDrift.Light.Medium400.n3409 (by decide +kernel)

theorem r3409 : DegreeReceipt 400 ⟨⟨(138281/100000),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3409

theorem r3407 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (138281/100000) r3408 r3409 (by decide +kernel) (by decide +kernel)

theorem cell3410 : Receipt ⟨⟨(53/40),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,44,(5037/10000),(201/500),0⟩ 8220699928481 Borcea.HighDrift.Light.Medium400.n3410 (by decide +kernel)

theorem r3410 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3410

theorem r3406 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3407 r3410 (by decide +kernel) (by decide +kernel)

theorem cell3412 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,23,(1181/2500),(201/500),0⟩ 348495025125 Borcea.HighDrift.Light.Medium400.n3412 (by decide +kernel)

theorem r3412 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell3412

theorem cell3415 : Receipt ⟨⟨(72031/50000),(37461/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(37461/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,91,(5041/10000),(73/200),0⟩ 139659916924756 Borcea.HighDrift.Light.Medium400.n3415 (by decide +kernel)

theorem r3415 : DegreeReceipt 400 ⟨⟨(72031/50000),(37461/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3415

theorem cell3416 : Receipt ⟨⟨(37461/25000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(37461/25000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,92,(4883/10000),(73/200),0⟩ 126023584996506 Borcea.HighDrift.Light.Medium400.n3416 (by decide +kernel)

theorem r3416 : DegreeReceipt 400 ⟨⟨(37461/25000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3416

theorem r3414 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (37461/25000) r3415 r3416 (by decide +kernel) (by decide +kernel)

theorem cell3417 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨32,23,(1181/2500),(201/500),0⟩ 432612330217 Borcea.HighDrift.Light.Medium400.n3417 (by decide +kernel)

theorem r3417 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3417

theorem r3413 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3414 r3417 (by decide +kernel) (by decide +kernel)

theorem r3411 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r3412 r3413 (by decide +kernel) (by decide +kernel)

theorem r3405 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (72031/50000) r3406 r3411 (by decide +kernel) (by decide +kernel)

theorem cell3420 : Receipt ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,98,(651/1250),(2/5),0⟩ 118364258965776 Borcea.HighDrift.Light.Medium400.n3420 (by decide +kernel)

theorem r3420 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3420

theorem cell3421 : Receipt ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,25,(5037/10000),(441/1000),0⟩ 351025382350 Borcea.HighDrift.Light.Medium400.n3421 (by decide +kernel)

theorem r3421 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3421

theorem r3419 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3420 r3421 (by decide +kernel) (by decide +kernel)

theorem cell3422 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,51,(1181/2500),(441/1000),0⟩ 6437640119654 Borcea.HighDrift.Light.Medium400.n3422 (by decide +kernel)

theorem r3422 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3422

theorem r3418 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (72031/50000) r3419 r3422 (by decide +kernel) (by decide +kernel)

theorem r3404 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/16) r3405 r3418 (by decide +kernel) (by decide +kernel)

theorem cell3423 : Receipt ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,25,(279/625),(513/1000),0⟩ 396314373731 Borcea.HighDrift.Light.Medium400.n3423 (by decide +kernel)

theorem r3423 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3423

theorem r3403 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r3404 r3423 (by decide +kernel) (by decide +kernel)

theorem r3309 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3403 (by decide +kernel) (by decide +kernel)

theorem cell3476 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,25,(2167/5000),(73/200),0⟩ 275466988550 Borcea.HighDrift.Light.Medium400.n3476 (by decide +kernel)

theorem r3476 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell3476

theorem cell3478 : Receipt ⟨⟨(249/160),(41797/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(41797/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,95,(2297/5000),(73/200),0⟩ 113507715776436 Borcea.HighDrift.Light.Medium400.n3478 (by decide +kernel)

theorem r3478 : DegreeReceipt 400 ⟨⟨(249/160),(41797/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3478

theorem cell3479 : Receipt ⟨⟨(41797/25000),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(41797/25000),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,49,(2167/5000),(73/200),0⟩ 5624272429839 Borcea.HighDrift.Light.Medium400.n3479 (by decide +kernel)

theorem r3479 : DegreeReceipt 400 ⟨⟨(41797/25000),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3479

theorem r3477 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (41797/25000) r3478 r3479 (by decide +kernel) (by decide +kernel)

theorem r3475 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r3476 r3477 (by decide +kernel) (by decide +kernel)

theorem cell3480 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,25,(2097/5000),(201/500),0⟩ 297366065290 Borcea.HighDrift.Light.Medium400.n3480 (by decide +kernel)

theorem r3480 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3480

theorem r3474 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3475 r3480 (by decide +kernel) (by decide +kernel)

theorem cell3481 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,53,(2097/5000),(441/1000),0⟩ 4467658774324 Borcea.HighDrift.Light.Medium400.n3481 (by decide +kernel)

theorem r3481 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3481

theorem r3473 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/16) r3474 r3481 (by decide +kernel) (by decide +kernel)

theorem cell3482 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨16,13,(991/2500),(513/1000),0⟩ 17663532884 Borcea.HighDrift.Light.Medium400.n3482 (by decide +kernel)

theorem r3482 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3482

theorem r3472 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r3473 r3482 (by decide +kernel) (by decide +kernel)

theorem r3424 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3472 (by decide +kernel) (by decide +kernel)

theorem r3308 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (249/160) r3309 r3424 (by decide +kernel) (by decide +kernel)

theorem cell3504 : Receipt ⟨⟨(53/40),(72031/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(72031/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,55,(5037/10000),(509/1000),0⟩ 5994786086525 Borcea.HighDrift.Light.Medium400.n3504 (by decide +kernel)

theorem r3504 : DegreeReceipt 400 ⟨⟨(53/40),(72031/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3504

theorem cell3505 : Receipt ⟨⟨(72031/50000),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(72031/50000),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,28,(1181/2500),(509/1000),0⟩ 309655388899 Borcea.HighDrift.Light.Medium400.n3505 (by decide +kernel)

theorem r3505 : DegreeReceipt 400 ⟨⟨(72031/50000),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3505

theorem r3503 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (72031/50000) r3504 r3505 (by decide +kernel) (by decide +kernel)

theorem cell3506 : Receipt ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨16,14,(279/625),(74/125),0⟩ 14158367208 Borcea.HighDrift.Light.Medium400.n3506 (by decide +kernel)

theorem r3506 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3506

end Borcea.MediumShape.Band400
