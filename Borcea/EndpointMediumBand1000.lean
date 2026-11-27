import Borcea.EndpointMediumBand1000B1
import Borcea.EndpointMediumBand1000B2
import Borcea.EndpointMediumBand1000B3

namespace Borcea.MediumShape.Band1000

theorem r2 : Receipt ⟨⟨(19/50),(263/200)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (339/400) r3 r46 (by decide +kernel) (by decide +kernel)

theorem r1 : Receipt ⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (263/200) r2 r75 (by decide +kernel) (by decide +kernel)

theorem covered : Receipt ⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ := r1

end Borcea.MediumShape.Band1000
