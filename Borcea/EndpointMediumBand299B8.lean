import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band299

theorem r185 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(13/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2273/2500) (by decide +kernel) (by decide +kernel)

theorem r188 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(27/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4611/5000) (by decide +kernel) (by decide +kernel)

theorem r190 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(4611/5000),(61/100),-1⟩ (by decide +kernel)

theorem r191 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(4611/5000),(61/100),-1⟩ (by decide +kernel)

theorem r189 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(27/32),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 450 r190 r191 (by decide +kernel) (by decide +kernel)

theorem r187 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (27/32) r188 r189 (by decide +kernel) (by decide +kernel)

theorem r192 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(2273/2500),(673/1000),-1⟩ (by decide +kernel)

theorem r186 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r187 r192 (by decide +kernel) (by decide +kernel)

theorem r184 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r185 r186 (by decide +kernel) (by decide +kernel)

theorem r194 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(4557/5000),(61/100),-1⟩ (by decide +kernel)

theorem r195 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(8971/10000),(673/1000),-1⟩ (by decide +kernel)

theorem r193 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r194 r195 (by decide +kernel) (by decide +kernel)

theorem r183 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (48673/100000) r184 r193 (by decide +kernel) (by decide +kernel)

theorem r197 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(2179/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r199 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,92,(1107/1250),(783/1000),-1⟩ (by decide +kernel)

theorem r200 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(2179/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r198 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (48673/100000) r199 r200 (by decide +kernel) (by decide +kernel)

theorem r196 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) r197 r198 (by decide +kernel) (by decide +kernel)

theorem r182 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r183 r196 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band299
