import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band299

theorem r151 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(13/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4557/5000) (by decide +kernel) (by decide +kernel)

theorem r154 : Receipt ⟨⟨(48673/100000),(25059/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,93,(9169/10000),(61/100),-1⟩ (by decide +kernel)

theorem r155 : Receipt ⟨⟨(25059/50000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(4557/5000),(61/100),-1⟩ (by decide +kernel)

theorem r153 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (25059/50000) r154 r155 (by decide +kernel) (by decide +kernel)

theorem r157 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(919/1000),(72/125),-1⟩ (by decide +kernel)

theorem r158 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(4557/5000),(61/100),-1⟩ (by decide +kernel)

theorem r156 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r157 r158 (by decide +kernel) (by decide +kernel)

theorem r152 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 r153 r156 (by decide +kernel) (by decide +kernel)

theorem r150 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r151 r152 (by decide +kernel) (by decide +kernel)

theorem r160 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.leaf _ ⟨32,24,(8971/10000),(673/1000),-1⟩ (by decide +kernel)

theorem r163 : Receipt ⟨⟨(48673/100000),(25059/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(1129/1250),(673/1000),-1⟩ (by decide +kernel)

theorem r164 : Receipt ⟨⟨(25059/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(8971/10000),(673/1000),-1⟩ (by decide +kernel)

theorem r162 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (25059/50000) r163 r164 (by decide +kernel) (by decide +kernel)

theorem r165 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(8971/10000),(673/1000),-1⟩ (by decide +kernel)

theorem r161 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 325 r162 r165 (by decide +kernel) (by decide +kernel)

theorem r159 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) r160 r161 (by decide +kernel) (by decide +kernel)

theorem r149 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r150 r159 (by decide +kernel) (by decide +kernel)

theorem r168 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(13/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4557/5000) (by decide +kernel) (by decide +kernel)

theorem r170 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(919/1000),(72/125),-1⟩ (by decide +kernel)

theorem r171 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(4557/5000),(61/100),-1⟩ (by decide +kernel)

theorem r169 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r170 r171 (by decide +kernel) (by decide +kernel)

theorem r167 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r168 r169 (by decide +kernel) (by decide +kernel)

theorem r172 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(8971/10000),(673/1000),-1⟩ (by decide +kernel)

theorem r166 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r167 r172 (by decide +kernel) (by decide +kernel)

theorem r148 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r149 r166 (by decide +kernel) (by decide +kernel)

theorem r174 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(2179/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r178 : Receipt ⟨⟨(48673/100000),(25059/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,93,(1781/2000),(73/100),-1⟩ (by decide +kernel)

theorem r179 : Receipt ⟨⟨(25059/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(8839/10000),(73/100),-1⟩ (by decide +kernel)

theorem r177 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (25059/50000) r178 r179 (by decide +kernel) (by decide +kernel)

theorem r180 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(2179/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r176 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r177 r180 (by decide +kernel) (by decide +kernel)

theorem r181 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(2179/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r175 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r176 r181 (by decide +kernel) (by decide +kernel)

theorem r173 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) r174 r175 (by decide +kernel) (by decide +kernel)

theorem r147 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r148 r173 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band299
