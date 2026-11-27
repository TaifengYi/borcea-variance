import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band299

theorem r83 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(3/4),(13/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4603/5000) (by decide +kernel) (by decide +kernel)

theorem r85 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(13/16),(27/32)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4603/5000) (by decide +kernel) (by decide +kernel)

theorem r88 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4709/5000) (by decide +kernel) (by decide +kernel)

theorem r89 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(27/32),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,85,(9313/10000),(673/1000),-1⟩ (by decide +kernel)

theorem r87 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r88 r89 (by decide +kernel) (by decide +kernel)

theorem r92 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4693/5000) (by decide +kernel) (by decide +kernel)

theorem r93 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(27/32),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,45,(2331/2500),(61/100),-1⟩ (by decide +kernel)

theorem r91 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r92 r93 (by decide +kernel) (by decide +kernel)

theorem r94 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(27/32),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,89,(4603/5000),(673/1000),-1⟩ (by decide +kernel)

theorem r90 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r91 r94 (by decide +kernel) (by decide +kernel)

theorem r86 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (42891/100000) r87 r90 (by decide +kernel) (by decide +kernel)

theorem r84 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (27/32) r85 r86 (by decide +kernel) (by decide +kernel)

theorem r82 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r83 r84 (by decide +kernel) (by decide +kernel)

theorem r97 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(3/4),(13/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (114/125) (by decide +kernel) (by decide +kernel)

theorem r99 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.leaf _ ⟨16,11,(114/125),(783/1000),-1⟩ (by decide +kernel)

theorem r101 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,43,(4607/5000),(73/100),-1⟩ (by decide +kernel)

theorem r102 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(13/16),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,43,(114/125),(783/1000),-1⟩ (by decide +kernel)

theorem r100 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r101 r102 (by decide +kernel) (by decide +kernel)

theorem r98 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) r99 r100 (by decide +kernel) (by decide +kernel)

theorem r96 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r97 r98 (by decide +kernel) (by decide +kernel)

theorem r103 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,89,(8991/10000),(783/1000),-1⟩ (by decide +kernel)

theorem r95 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (42891/100000) r96 r103 (by decide +kernel) (by decide +kernel)

theorem r81 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r82 r95 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band299
