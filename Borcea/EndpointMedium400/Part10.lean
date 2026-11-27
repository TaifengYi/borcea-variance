import Borcea.EndpointMedium400.Prices10
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part09

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem r3502 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r3503 r3506 (by decide +kernel) (by decide +kernel)

theorem r3484 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3502 (by decide +kernel) (by decide +kernel)

theorem cell3513 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,29,(991/2500),(74/125),0⟩ 218255739751 Borcea.HighDrift.Light.Medium400.n3513 (by decide +kernel)

theorem r3513 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3513

theorem r3507 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3513 (by decide +kernel) (by decide +kernel)

theorem r3483 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (249/160) r3484 r3507 (by decide +kernel) (by decide +kernel)

theorem r3307 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/8) r3308 r3483 (by decide +kernel) (by decide +kernel)

theorem cell3530 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,54,(3561/10000),(513/1000),0⟩ 4096108736057 Borcea.HighDrift.Light.Medium400.n3530 (by decide +kernel)

theorem r3530 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3530

theorem r3516 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3530 (by decide +kernel) (by decide +kernel)

theorem cell3537 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,28,(323/1000),(513/1000),0⟩ 170409463391 Borcea.HighDrift.Light.Medium400.n3537 (by decide +kernel)

theorem r3537 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3537

theorem r3531 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3537 (by decide +kernel) (by decide +kernel)

theorem r3515 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r3516 r3531 (by decide +kernel) (by decide +kernel)

theorem cell3539 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,58,(3561/10000),(74/125),0⟩ 2977208074642 Borcea.HighDrift.Light.Medium400.n3539 (by decide +kernel)

theorem r3539 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3539

theorem cell3540 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,29,(323/1000),(74/125),0⟩ 121555042376 Borcea.HighDrift.Light.Medium400.n3540 (by decide +kernel)

theorem r3540 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3540

theorem r3538 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r3539 r3540 (by decide +kernel) (by decide +kernel)

theorem r3514 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/8) r3515 r3538 (by decide +kernel) (by decide +kernel)

theorem r3306 : DegreeReceipt 400 ⟨⟨(53/40),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (143/80) r3307 r3514 (by decide +kernel) (by decide +kernel)

theorem r2522 : DegreeReceipt 400 ⟨⟨(53/40),(9/4)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/4) r2523 r3306 (by decide +kernel) (by decide +kernel)

theorem cell3550 : Receipt ⟨⟨(53/40),(249/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(249/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,59,(279/625),(29/40),-1⟩ 2821630714389 Borcea.HighDrift.Light.Medium400.n3550 (by decide +kernel)

theorem r3550 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3550

theorem r3544 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3550 (by decide +kernel) (by decide +kernel)

theorem cell3553 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,30,(991/2500),(29/40),-1⟩ 100394612545 Borcea.HighDrift.Light.Medium400.n3553 (by decide +kernel)

theorem r3553 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3553

theorem r3551 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3553 (by decide +kernel) (by decide +kernel)

theorem r3543 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (249/160) r3544 r3551 (by decide +kernel) (by decide +kernel)

theorem cell3556 : Receipt ⟨⟨(53/40),(249/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(249/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,30,(279/625),(783/1000),-1⟩ 183724899683 Borcea.HighDrift.Light.Medium400.n3556 (by decide +kernel)

theorem r3556 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3556

theorem cell3557 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨16,15,(991/2500),(783/1000),-1⟩ 8566424982 Borcea.HighDrift.Light.Medium400.n3557 (by decide +kernel)

theorem r3557 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3557

theorem r3555 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (249/160) r3556 r3557 (by decide +kernel) (by decide +kernel)

theorem cell3559 : Receipt ⟨⟨(53/40),(143/80)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(143/80)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,30,(991/2500),(811/1000),-1⟩ 120813319744 Borcea.HighDrift.Light.Medium400.n3559 (by decide +kernel)

theorem r3559 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3559

theorem cell3561 : Receipt ⟨⟨(53/40),(249/160)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(53/40),(249/160)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,124,(279/625),(837/1000),128⟩ 29450237047220 Borcea.HighDrift.Light.Medium400.n3561 (by decide +kernel)

theorem r3561 : DegreeReceipt 400 ⟨⟨(53/40),(249/160)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3561

theorem cell3562 : Receipt ⟨⟨(249/160),(143/80)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(249/160),(143/80)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,125,(991/2500),(837/1000),192⟩ 22362173136104 Borcea.HighDrift.Light.Medium400.n3562 (by decide +kernel)

theorem r3562 : DegreeReceipt 400 ⟨⟨(249/160),(143/80)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3562

theorem r3560 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (249/160) r3561 r3562 (by decide +kernel) (by decide +kernel)

theorem r3558 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r3559 r3560 (by decide +kernel) (by decide +kernel)

theorem r3554 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/8) r3555 r3558 (by decide +kernel) (by decide +kernel)

theorem r3542 : DegreeReceipt 400 ⟨⟨(53/40),(143/80)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/4) r3543 r3554 (by decide +kernel) (by decide +kernel)

theorem cell3566 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,30,(3561/10000),(331/500),0⟩ 119078562586 Borcea.HighDrift.Light.Medium400.n3566 (by decide +kernel)

theorem r3566 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3566

theorem cell3567 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,61,(3561/10000),(29/40),-1⟩ 769293556220 Borcea.HighDrift.Light.Medium400.n3567 (by decide +kernel)

theorem r3567 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3567

theorem r3565 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/8) r3566 r3567 (by decide +kernel) (by decide +kernel)

theorem cell3570 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,31,(323/1000),(29/40),-1⟩ 85746870422 Borcea.HighDrift.Light.Medium400.n3570 (by decide +kernel)

theorem r3570 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3570

theorem r3568 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3570 (by decide +kernel) (by decide +kernel)

theorem r3564 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r3565 r3568 (by decide +kernel) (by decide +kernel)

theorem cell3573 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,61,(3561/10000),(783/1000),-1⟩ 427268446521 Borcea.HighDrift.Light.Medium400.n3573 (by decide +kernel)

theorem r3573 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3573

theorem cell3574 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,31,(323/1000),(783/1000),-1⟩ 47733992522 Borcea.HighDrift.Light.Medium400.n3574 (by decide +kernel)

theorem r3574 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3574

theorem r3572 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r3573 r3574 (by decide +kernel) (by decide +kernel)

theorem cell3576 : Receipt ⟨⟨(143/80),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,31,(323/1000),(811/1000),-1⟩ 75294525620 Borcea.HighDrift.Light.Medium400.n3576 (by decide +kernel)

theorem r3576 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3576

theorem cell3578 : Receipt ⟨⟨(143/80),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,31,(323/1000),(103/125),-1⟩ 52870146221 Borcea.HighDrift.Light.Medium400.n3578 (by decide +kernel)

theorem r3578 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3578

theorem cell3580 : Receipt ⟨⟨(143/80),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,125,(323/1000),(831/1000),-1⟩ 9433445509402 Borcea.HighDrift.Light.Medium400.n3580 (by decide +kernel)

theorem r3580 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3580

end Borcea.MediumShape.Band400
