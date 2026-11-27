import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large080
import Borcea.EndpointArchiveReplay.Large081
import Borcea.EndpointArchiveReplay.Large082
import Borcea.EndpointArchiveReplay.Large083
import Borcea.EndpointArchiveReplay.Large084
import Borcea.EndpointArchiveReplay.Large085
import Borcea.EndpointArchiveReplay.Large086
import Borcea.EndpointArchiveReplay.Large087

namespace Borcea.ExteriorReplay.LargeTree080
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨231875000000,233437500000,673076923,721153846⟩ :=
  ⟨26,by decide +kernel,Large080.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨231875000000,232656250000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large080.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨231875000000,232265625000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large080.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨231875000000,232070312500,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large080.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨232070312500,232265625000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large080.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨232265625000,232656250000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large080.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨232265625000,232656250000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large080.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨232656250000,233437500000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large080.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨232656250000,233046875000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large080.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨232656250000,233046875000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large080.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨233046875000,233437500000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large080.l10⟩

private theorem l11 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨233046875000,233437500000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large080.l11⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) (.leaf 35))))))) ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))))))
def box : Box := ⟨231875000000,233437500000,673076923,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨⟨l8,l9⟩,⟨l10,l11⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree080

namespace Borcea.ExteriorReplay.LargeTree081
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨233437500000,235000000000,673076923,721153846⟩ :=
  ⟨26,by decide +kernel,Large081.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨233437500000,234218750000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large081.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨233437500000,233828125000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large081.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨233437500000,233828125000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large081.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨233828125000,234218750000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large081.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨233828125000,234218750000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large081.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨234218750000,235000000000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large081.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨234218750000,234609375000,745192308,769230770⟩ :=
  ⟨26,by decide +kernel,Large081.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨234609375000,235000000000,745192308,769230770⟩ :=
  ⟨26,by decide +kernel,Large081.l8⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨233437500000,235000000000,673076923,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨l7,l8⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree081

namespace Borcea.ExteriorReplay.LargeTree082
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 27) ⟨235000000000,247500000000,0,384615385⟩ :=
  ⟨28,by decide +kernel,Large082.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 27) ⟨247500000000,260000000000,0,384615385⟩ :=
  ⟨29,by decide +kernel,Large082.l1⟩

def tree : Tree := (.splitK (.leaf 27) (.leaf 27))
def box : Box := ⟨235000000000,260000000000,0,384615385⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.LargeTree082

namespace Borcea.ExteriorReplay.LargeTree083
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨235000000000,241250000000,384615385,576923077⟩ :=
  ⟨27,by decide +kernel,Large083.l0⟩

def tree : Tree := .leaf 31
def box : Box := ⟨235000000000,241250000000,384615385,576923077⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree083

namespace Borcea.ExteriorReplay.LargeTree084
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨235000000000,238125000000,576923077,673076923⟩ :=
  ⟨27,by decide +kernel,Large084.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨235000000000,238125000000,576923077,673076923⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree084

namespace Borcea.ExteriorReplay.LargeTree085
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨235000000000,236562500000,673076923,721153846⟩ :=
  ⟨26,by decide +kernel,Large085.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨235000000000,235781250000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large085.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨235000000000,235390625000,745192308,769230770⟩ :=
  ⟨26,by decide +kernel,Large085.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨235390625000,235781250000,745192308,769230770⟩ :=
  ⟨26,by decide +kernel,Large085.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨235781250000,236562500000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large085.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨235781250000,236171875000,745192308,769230770⟩ :=
  ⟨26,by decide +kernel,Large085.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨236171875000,236562500000,745192308,769230770⟩ :=
  ⟨26,by decide +kernel,Large085.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨235000000000,236562500000,673076923,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree085

namespace Borcea.ExteriorReplay.LargeTree086
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨236562500000,238125000000,673076923,721153846⟩ :=
  ⟨27,by decide +kernel,Large086.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨236562500000,237343750000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large086.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨236562500000,236953125000,745192308,769230770⟩ :=
  ⟨26,by decide +kernel,Large086.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨236953125000,237343750000,745192308,769230770⟩ :=
  ⟨27,by decide +kernel,Large086.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨237343750000,238125000000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large086.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨237343750000,238125000000,745192308,769230770⟩ :=
  ⟨27,by decide +kernel,Large086.l5⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) (.leaf 35))))))
def box : Box := ⟨236562500000,238125000000,673076923,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree086

namespace Borcea.ExteriorReplay.LargeTree087
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨238125000000,241250000000,576923077,673076923⟩ :=
  ⟨27,by decide +kernel,Large087.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨238125000000,239687500000,673076923,721153846⟩ :=
  ⟨27,by decide +kernel,Large087.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨238125000000,238906250000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large087.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨238125000000,238906250000,745192308,769230770⟩ :=
  ⟨27,by decide +kernel,Large087.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨238906250000,239687500000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large087.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨238906250000,239687500000,745192308,769230770⟩ :=
  ⟨27,by decide +kernel,Large087.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨239687500000,241250000000,673076923,721153846⟩ :=
  ⟨27,by decide +kernel,Large087.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨239687500000,240468750000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large087.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨239687500000,240468750000,745192308,769230770⟩ :=
  ⟨27,by decide +kernel,Large087.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨240468750000,241250000000,721153846,745192308⟩ :=
  ⟨27,by decide +kernel,Large087.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨240468750000,241250000000,745192308,769230770⟩ :=
  ⟨27,by decide +kernel,Large087.l10⟩

def tree : Tree := (.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))) ((.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))))))
def box : Box := ⟨238125000000,241250000000,576923077,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree087
