import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r5 : Receipt ⟨⟨(19/50),(491/800)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8209/10000) (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
