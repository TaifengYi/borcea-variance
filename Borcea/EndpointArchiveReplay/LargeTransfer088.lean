import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large088
import Borcea.EndpointArchiveReplay.Large089
import Borcea.EndpointArchiveReplay.Large090
import Borcea.EndpointArchiveReplay.Large091
import Borcea.EndpointArchiveReplay.Large092
import Borcea.EndpointArchiveReplay.Large093
import Borcea.EndpointArchiveReplay.Large094
import Borcea.EndpointArchiveReplay.Large095

namespace Borcea.ExteriorReplay.LargeTree088
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨241250000000,247500000000,384615385,576923077⟩ :=
  ⟨28,by decide +kernel,Large088.l0⟩

def tree : Tree := .leaf 31
def box : Box := ⟨241250000000,247500000000,384615385,576923077⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree088

namespace Borcea.ExteriorReplay.LargeTree089
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨241250000000,244375000000,576923077,673076923⟩ :=
  ⟨27,by decide +kernel,Large089.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨241250000000,242812500000,673076923,721153846⟩ :=
  ⟨27,by decide +kernel,Large089.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨241250000000,242031250000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large089.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨241250000000,242031250000,745192308,769230770⟩ :=
  ⟨27,by decide +kernel,Large089.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨242031250000,242812500000,721153846,769230770⟩ :=
  ⟨27,by decide +kernel,Large089.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨242812500000,244375000000,673076923,721153846⟩ :=
  ⟨27,by decide +kernel,Large089.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨242812500000,243593750000,721153846,769230770⟩ :=
  ⟨27,by decide +kernel,Large089.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨243593750000,244375000000,721153846,769230770⟩ :=
  ⟨27,by decide +kernel,Large089.l7⟩

def tree : Tree := (.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) (.leaf 35))) (.leaf 35))))) ((.splitY (.leaf 33) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨241250000000,244375000000,576923077,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree089

namespace Borcea.ExteriorReplay.LargeTree090
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨244375000000,247500000000,576923077,673076923⟩ :=
  ⟨28,by decide +kernel,Large090.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨244375000000,245937500000,673076923,721153846⟩ :=
  ⟨27,by decide +kernel,Large090.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨244375000000,245156250000,721153846,769230770⟩ :=
  ⟨27,by decide +kernel,Large090.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨245156250000,245937500000,721153846,769230770⟩ :=
  ⟨27,by decide +kernel,Large090.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨245937500000,247500000000,673076923,721153846⟩ :=
  ⟨28,by decide +kernel,Large090.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨245937500000,246718750000,721153846,769230770⟩ :=
  ⟨27,by decide +kernel,Large090.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨246718750000,247500000000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large090.l6⟩

def tree : Tree := (.splitY (.leaf 32) ((.splitK ((.splitY (.leaf 33) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 33) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨244375000000,247500000000,576923077,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree090

namespace Borcea.ExteriorReplay.LargeTree091
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨247500000000,253750000000,384615385,576923077⟩ :=
  ⟨28,by decide +kernel,Large091.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨247500000000,250625000000,576923077,673076923⟩ :=
  ⟨28,by decide +kernel,Large091.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨247500000000,249062500000,673076923,721153846⟩ :=
  ⟨28,by decide +kernel,Large091.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨247500000000,248281250000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large091.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨248281250000,249062500000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large091.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨249062500000,250625000000,673076923,721153846⟩ :=
  ⟨28,by decide +kernel,Large091.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨249062500000,250625000000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large091.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨250625000000,253750000000,576923077,673076923⟩ :=
  ⟨28,by decide +kernel,Large091.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨250625000000,252187500000,673076923,721153846⟩ :=
  ⟨28,by decide +kernel,Large091.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨250625000000,252187500000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large091.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨252187500000,253750000000,673076923,721153846⟩ :=
  ⟨28,by decide +kernel,Large091.l10⟩

private theorem l11 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨252187500000,253750000000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large091.l11⟩

def tree : Tree := (.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 32) ((.splitK ((.splitY (.leaf 33) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 33) (.leaf 35))))))) ((.splitY (.leaf 32) ((.splitK ((.splitY (.leaf 33) (.leaf 35))) ((.splitY (.leaf 33) (.leaf 35))))))))))
def box : Box := ⟨247500000000,253750000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨⟨l8,l9⟩,⟨l10,l11⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree091

namespace Borcea.ExteriorReplay.LargeTree092
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨253750000000,260000000000,384615385,576923077⟩ :=
  ⟨29,by decide +kernel,Large092.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨253750000000,256875000000,576923077,673076923⟩ :=
  ⟨29,by decide +kernel,Large092.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨253750000000,255312500000,673076923,721153846⟩ :=
  ⟨28,by decide +kernel,Large092.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨253750000000,255312500000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large092.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨255312500000,256875000000,673076923,721153846⟩ :=
  ⟨29,by decide +kernel,Large092.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨255312500000,256875000000,721153846,769230770⟩ :=
  ⟨28,by decide +kernel,Large092.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨256875000000,260000000000,576923077,673076923⟩ :=
  ⟨29,by decide +kernel,Large092.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨256875000000,258437500000,673076923,721153846⟩ :=
  ⟨29,by decide +kernel,Large092.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨256875000000,258437500000,721153846,769230770⟩ :=
  ⟨29,by decide +kernel,Large092.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨258437500000,260000000000,673076923,769230770⟩ :=
  ⟨29,by decide +kernel,Large092.l9⟩

def tree : Tree := (.splitY (.leaf 30) ((.splitK ((.splitY (.leaf 32) ((.splitK ((.splitY (.leaf 33) (.leaf 35))) ((.splitY (.leaf 32) (.leaf 35))))))) ((.splitY (.leaf 32) ((.splitK ((.splitY (.leaf 32) (.leaf 35))) (.leaf 35))))))))
def box : Box := ⟨253750000000,260000000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree092

namespace Borcea.ExteriorReplay.LargeTree093
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 25) ⟨260000000000,272500000000,0,384615385⟩ :=
  ⟨31,by decide +kernel,Large093.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 25) ⟨272500000000,285000000000,0,384615385⟩ :=
  ⟨32,by decide +kernel,Large093.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 24) ⟨285000000000,297500000000,0,384615385⟩ :=
  ⟨33,by decide +kernel,Large093.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 23) ⟨297500000000,310000000000,0,384615385⟩ :=
  ⟨35,by decide +kernel,Large093.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 25) (.leaf 25))) ((.splitK (.leaf 24) (.leaf 23))))
def box : Box := ⟨260000000000,310000000000,0,384615385⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.LargeTree093

namespace Borcea.ExteriorReplay.LargeTree094
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨260000000000,266250000000,384615385,576923077⟩ :=
  ⟨30,by decide +kernel,Large094.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨260000000000,263125000000,576923077,673076923⟩ :=
  ⟨29,by decide +kernel,Large094.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨260000000000,261562500000,673076923,769230770⟩ :=
  ⟨29,by decide +kernel,Large094.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨261562500000,263125000000,673076923,769230770⟩ :=
  ⟨29,by decide +kernel,Large094.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨263125000000,266250000000,576923077,673076923⟩ :=
  ⟨30,by decide +kernel,Large094.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨263125000000,264687500000,673076923,769230770⟩ :=
  ⟨29,by decide +kernel,Large094.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨264687500000,266250000000,673076923,769230770⟩ :=
  ⟨29,by decide +kernel,Large094.l6⟩

def tree : Tree := (.splitY (.leaf 30) ((.splitK ((.splitY (.leaf 31) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 31) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨260000000000,266250000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree094

namespace Borcea.ExteriorReplay.LargeTree095
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 29) ⟨266250000000,272500000000,384615385,576923077⟩ :=
  ⟨30,by decide +kernel,Large095.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨266250000000,269375000000,576923077,673076923⟩ :=
  ⟨30,by decide +kernel,Large095.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨266250000000,267812500000,673076923,769230770⟩ :=
  ⟨30,by decide +kernel,Large095.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨267812500000,269375000000,673076923,769230770⟩ :=
  ⟨30,by decide +kernel,Large095.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨269375000000,272500000000,576923077,673076923⟩ :=
  ⟨30,by decide +kernel,Large095.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨269375000000,270937500000,673076923,769230770⟩ :=
  ⟨30,by decide +kernel,Large095.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨270937500000,272500000000,673076923,769230770⟩ :=
  ⟨30,by decide +kernel,Large095.l6⟩

def tree : Tree := (.splitY (.leaf 29) ((.splitK ((.splitY (.leaf 31) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 31) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨266250000000,272500000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree095
