import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r65 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2347/2500) (by decide +kernel) (by decide +kernel)

theorem r67 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(9477/10000),(163/250),64⟩ (by decide +kernel)

theorem r68 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(2347/2500),(163/250),64⟩ (by decide +kernel)

theorem r66 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (20461/50000) r67 r68 (by decide +kernel) (by decide +kernel)

theorem r64 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r65 r66 (by decide +kernel) (by decide +kernel)

theorem r69 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(9279/10000),(719/1000),48⟩ (by decide +kernel)

theorem r63 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r64 r69 (by decide +kernel) (by decide +kernel)

theorem r70 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,127,(4539/5000),(837/1000),32⟩ (by decide +kernel)

theorem r62 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r63 r70 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
