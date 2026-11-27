import Borcea.EndpointMedium400.Prices11
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part10

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem cell3583 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,125,(3561/10000),(417/500),256⟩ 6471784636421 Borcea.HighDrift.Light.Medium400.n3583 (by decide +kernel)

theorem r3583 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3583

theorem cell3584 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,126,(323/1000),(417/500),256⟩ 13964005497919 Borcea.HighDrift.Light.Medium400.n3584 (by decide +kernel)

theorem r3584 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3584

theorem r3582 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r3583 r3584 (by decide +kernel) (by decide +kernel)

theorem cell3587 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,125,(3561/10000),(209/250),192⟩ 6235259282579 Borcea.HighDrift.Light.Medium400.n3587 (by decide +kernel)

theorem r3587 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3587

theorem cell3588 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,126,(323/1000),(209/250),256⟩ 13409872732227 Borcea.HighDrift.Light.Medium400.n3588 (by decide +kernel)

theorem r3588 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3588

theorem r3586 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r3587 r3588 (by decide +kernel) (by decide +kernel)

theorem cell3593 : Receipt ⟨⟨(143/80),(9/4)⟩,⟨(9961/10000),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(9/4)⟩,⟨(9961/10000),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,126,(323/1000),(837/1000),256⟩ 10247694260235 Borcea.HighDrift.Light.Medium400.n3593 (by decide +kernel)

theorem r3593 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(9961/10000),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3593

theorem r3589 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(9961/10000),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3593 (by decide +kernel) (by decide +kernel)

theorem r3585 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(99219/100000),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (9961/10000) r3586 r3589 (by decide +kernel) (by decide +kernel)

theorem r3581 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(49219/50000),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (99219/100000) r3582 r3585 (by decide +kernel) (by decide +kernel)

theorem r3579 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(31/32),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (49219/50000) r3580 r3581 (by decide +kernel) (by decide +kernel)

theorem r3577 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (31/32) r3578 r3579 (by decide +kernel) (by decide +kernel)

theorem r3575 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r3576 r3577 (by decide +kernel) (by decide +kernel)

theorem r3571 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/8) r3572 r3575 (by decide +kernel) (by decide +kernel)

theorem r3563 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/4) r3564 r3571 (by decide +kernel) (by decide +kernel)

theorem r3541 : DegreeReceipt 400 ⟨⟨(53/40),(9/4)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (143/80) r3542 r3563 (by decide +kernel) (by decide +kernel)

theorem r2521 : DegreeReceipt 400 ⟨⟨(53/40),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/2) r2522 r3541 (by decide +kernel) (by decide +kernel)

theorem r1 : DegreeReceipt 400 ⟨⟨(2/5),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (53/40) r2 r2521 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band400
