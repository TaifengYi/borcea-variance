import Borcea.EndpointMediumBand500B1
import Borcea.EndpointMediumBand500B2
import Borcea.EndpointMediumBand500B3
import Borcea.EndpointMediumBand500B4
import Borcea.EndpointMediumBand500B5
import Borcea.EndpointMediumBand500B6
import Borcea.EndpointMediumBand500B7
import Borcea.EndpointMediumBand500B8
import Borcea.EndpointMediumBand500B9
import Borcea.EndpointMediumBand500B10
import Borcea.EndpointMediumBand500B11
import Borcea.EndpointMediumBand500B12
import Borcea.EndpointMediumBand500B13
import Borcea.EndpointMediumBand500B14

namespace Borcea.MediumShape.Band500

theorem r10 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r11 r62 (by decide +kernel) (by decide +kernel)

theorem r9 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (10961/25000) r10 r71 (by decide +kernel) (by decide +kernel)

theorem r7 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r8 r9 (by decide +kernel) (by decide +kernel)

theorem r6 : Receipt ⟨⟨(19/50),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (6211/12500) r7 r100 (by decide +kernel) (by decide +kernel)

theorem r4 : Receipt ⟨⟨(19/50),(491/800)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r5 r6 (by decide +kernel) (by decide +kernel)

theorem r145 : Receipt ⟨⟨(491/800),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (73063/100000) r146 r177 (by decide +kernel) (by decide +kernel)

theorem r3 : Receipt ⟨⟨(19/50),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (491/800) r4 r145 (by decide +kernel) (by decide +kernel)

theorem r208 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r209 r260 (by decide +kernel) (by decide +kernel)

theorem r2 : Receipt ⟨⟨(19/50),(263/200)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (339/400) r3 r208 (by decide +kernel) (by decide +kernel)

theorem r299 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r300 r333 (by decide +kernel) (by decide +kernel)

theorem r298 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r299 r386 (by decide +kernel) (by decide +kernel)

theorem r297 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r298 r421 (by decide +kernel) (by decide +kernel)

theorem r1 : Receipt ⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (263/200) r2 r297 (by decide +kernel) (by decide +kernel)

theorem covered : Receipt ⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ := r1

end Borcea.MediumShape.Band500
