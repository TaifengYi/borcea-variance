import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band299

theorem r108 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(13/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2273/2500) (by decide +kernel) (by decide +kernel)

theorem r112 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(27/32)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4611/5000) (by decide +kernel) (by decide +kernel)

theorem r115 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(27/32),(42969/50000)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4637/5000) (by decide +kernel) (by decide +kernel)

theorem r118 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(42969/50000),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,45,(9339/10000),(72/125),-1⟩ (by decide +kernel)

theorem r119 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(42969/50000),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,45,(4637/5000),(61/100),-1⟩ (by decide +kernel)

theorem r117 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(42969/50000),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r118 r119 (by decide +kernel) (by decide +kernel)

theorem r120 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(42969/50000),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,90,(4637/5000),(61/100),-1⟩ (by decide +kernel)

theorem r116 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(42969/50000),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 r117 r120 (by decide +kernel) (by decide +kernel)

theorem r114 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (42969/50000) r115 r116 (by decide +kernel) (by decide +kernel)

theorem r123 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(2323/2500),(72/125),-1⟩ (by decide +kernel)

theorem r124 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(4611/5000),(61/100),-1⟩ (by decide +kernel)

theorem r122 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r123 r124 (by decide +kernel) (by decide +kernel)

theorem r125 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(4611/5000),(61/100),-1⟩ (by decide +kernel)

theorem r121 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 r122 r125 (by decide +kernel) (by decide +kernel)

theorem r113 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (11807/25000) r114 r121 (by decide +kernel) (by decide +kernel)

theorem r111 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (27/32) r112 r113 (by decide +kernel) (by decide +kernel)

theorem r127 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(13/16),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,90,(183/200),(673/1000),-1⟩ (by decide +kernel)

theorem r128 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,92,(2273/2500),(673/1000),-1⟩ (by decide +kernel)

theorem r126 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (11807/25000) r127 r128 (by decide +kernel) (by decide +kernel)

theorem r110 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r111 r126 (by decide +kernel) (by decide +kernel)

theorem r131 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(27/32)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4611/5000) (by decide +kernel) (by decide +kernel)

theorem r133 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,90,(4637/5000),(61/100),-1⟩ (by decide +kernel)

theorem r134 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(4611/5000),(61/100),-1⟩ (by decide +kernel)

theorem r132 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (11807/25000) r133 r134 (by decide +kernel) (by decide +kernel)

theorem r130 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (27/32) r131 r132 (by decide +kernel) (by decide +kernel)

theorem r135 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,92,(2273/2500),(673/1000),-1⟩ (by decide +kernel)

theorem r129 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r130 r135 (by decide +kernel) (by decide +kernel)

theorem r109 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r110 r129 (by decide +kernel) (by decide +kernel)

theorem r107 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r108 r109 (by decide +kernel) (by decide +kernel)

theorem r137 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(1107/1250),(783/1000),-1⟩ (by decide +kernel)

theorem r141 : Receipt ⟨⟨(22891/50000),(11807/25000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,45,(4517/5000),(73/100),-1⟩ (by decide +kernel)

theorem r142 : Receipt ⟨⟨(11807/25000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(897/1000),(73/100),-1⟩ (by decide +kernel)

theorem r140 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (11807/25000) r141 r142 (by decide +kernel) (by decide +kernel)

theorem r143 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,92,(1107/1250),(783/1000),-1⟩ (by decide +kernel)

theorem r139 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r140 r143 (by decide +kernel) (by decide +kernel)

theorem r145 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(897/1000),(73/100),-1⟩ (by decide +kernel)

theorem r146 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(1107/1250),(783/1000),-1⟩ (by decide +kernel)

theorem r144 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r145 r146 (by decide +kernel) (by decide +kernel)

theorem r138 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r139 r144 (by decide +kernel) (by decide +kernel)

theorem r136 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) r137 r138 (by decide +kernel) (by decide +kernel)

theorem r106 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r107 r136 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band299
