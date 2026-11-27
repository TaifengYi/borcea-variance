import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large032
import Borcea.EndpointArchiveReplay.Large033
import Borcea.EndpointArchiveReplay.Large034
import Borcea.EndpointArchiveReplay.Large035
import Borcea.EndpointArchiveReplay.Large036
import Borcea.EndpointArchiveReplay.Large037
import Borcea.EndpointArchiveReplay.Large038
import Borcea.EndpointArchiveReplay.Large039

namespace Borcea.ExteriorReplay.LargeTree032
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨210000000000,213125000000,540625000,630729167⟩ :=
  ⟨24,by decide +kernel,Large032.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨210000000000,213125000000,540625000,630729167⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree032

namespace Borcea.ExteriorReplay.LargeTree033
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨210000000000,211562500000,630729167,675781250⟩ :=
  ⟨24,by decide +kernel,Large033.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨210000000000,210781250000,675781250,698307292⟩ :=
  ⟨24,by decide +kernel,Large033.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨210000000000,210390625000,698307292,709570313⟩ :=
  ⟨24,by decide +kernel,Large033.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨210000000000,210390625000,709570313,720833334⟩ :=
  ⟨24,by decide +kernel,Large033.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨210390625000,210781250000,698307292,709570313⟩ :=
  ⟨24,by decide +kernel,Large033.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨210390625000,210781250000,709570313,720833334⟩ :=
  ⟨24,by decide +kernel,Large033.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨210781250000,211562500000,675781250,698307292⟩ :=
  ⟨24,by decide +kernel,Large033.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨210781250000,211171875000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large033.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨211171875000,211562500000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large033.l8⟩

def tree : Tree := (.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) (.leaf 34))) ((.splitY (.leaf 33) (.leaf 34))))))) ((.splitY (.leaf 33) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨210000000000,211562500000,630729167,720833334⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨l7,l8⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree033

namespace Borcea.ExteriorReplay.LargeTree034
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨211562500000,213125000000,630729167,675781250⟩ :=
  ⟨24,by decide +kernel,Large034.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨211562500000,212343750000,675781250,698307292⟩ :=
  ⟨24,by decide +kernel,Large034.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨211562500000,211953125000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large034.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨211953125000,212343750000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large034.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨212343750000,213125000000,675781250,698307292⟩ :=
  ⟨24,by decide +kernel,Large034.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨212343750000,212734375000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large034.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨212734375000,213125000000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large034.l6⟩

def tree : Tree := (.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 33) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨211562500000,213125000000,630729167,720833334⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree034

namespace Borcea.ExteriorReplay.LargeTree035
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨213125000000,216250000000,540625000,630729167⟩ :=
  ⟨25,by decide +kernel,Large035.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨213125000000,214687500000,630729167,675781250⟩ :=
  ⟨24,by decide +kernel,Large035.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨213125000000,213906250000,675781250,698307292⟩ :=
  ⟨24,by decide +kernel,Large035.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨213125000000,213515625000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large035.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨213515625000,213906250000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large035.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨213906250000,214687500000,675781250,698307292⟩ :=
  ⟨24,by decide +kernel,Large035.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨213906250000,214687500000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large035.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨214687500000,216250000000,630729167,675781250⟩ :=
  ⟨25,by decide +kernel,Large035.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨214687500000,215468750000,675781250,698307292⟩ :=
  ⟨24,by decide +kernel,Large035.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨214687500000,215468750000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large035.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨215468750000,216250000000,675781250,698307292⟩ :=
  ⟨25,by decide +kernel,Large035.l10⟩

private theorem l11 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨215468750000,216250000000,698307292,720833334⟩ :=
  ⟨24,by decide +kernel,Large035.l11⟩

def tree : Tree := (.splitY (.leaf 32) ((.splitK ((.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 33) (.leaf 34))))))) ((.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) (.leaf 34))) ((.splitY (.leaf 33) (.leaf 34))))))))))
def box : Box := ⟨213125000000,216250000000,540625000,720833334⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨⟨l8,l9⟩,⟨l10,l11⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree035

namespace Borcea.ExteriorReplay.LargeTree036
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 22) ⟨216250000000,222500000000,0,370833333⟩ :=
  ⟨26,by decide +kernel,Large036.l0⟩

def tree : Tree := .leaf 22
def box : Box := ⟨216250000000,222500000000,0,370833333⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree036

namespace Borcea.ExteriorReplay.LargeTree037
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨216250000000,222500000000,370833333,556250000⟩ :=
  ⟨25,by decide +kernel,Large037.l0⟩

def tree : Tree := .leaf 31
def box : Box := ⟨216250000000,222500000000,370833333,556250000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree037

namespace Borcea.ExteriorReplay.LargeTree038
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨216250000000,219375000000,556250000,648958333⟩ :=
  ⟨25,by decide +kernel,Large038.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨216250000000,219375000000,556250000,648958333⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree038

namespace Borcea.ExteriorReplay.LargeTree039
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨216250000000,217812500000,648958333,695312500⟩ :=
  ⟨25,by decide +kernel,Large039.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨216250000000,217812500000,648958333,695312500⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree039
