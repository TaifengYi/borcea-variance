import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded000
import Borcea.EndpointArchiveReplay.Bounded001
import Borcea.EndpointArchiveReplay.Bounded002
import Borcea.EndpointArchiveReplay.Bounded003
import Borcea.EndpointArchiveReplay.Bounded004
import Borcea.EndpointArchiveReplay.Bounded005
import Borcea.EndpointArchiveReplay.Bounded006
import Borcea.EndpointArchiveReplay.Bounded007

namespace Borcea.ExteriorReplay.BoundedTree000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 33) ⟨230000000000,231906250000,769230769,818782051⟩ :=
  ⟨26,by decide +kernel,Bounded000.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨230000000000,231906250000,818782051,868333334⟩ :=
  ⟨26,by decide +kernel,Bounded000.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 33) ⟨231906250000,233812500000,769230769,818782051⟩ :=
  ⟨26,by decide +kernel,Bounded000.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨231906250000,233812500000,818782051,868333334⟩ :=
  ⟨26,by decide +kernel,Bounded000.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 33) ⟨233812500000,235718750000,769230769,818782051⟩ :=
  ⟨26,by decide +kernel,Bounded000.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨233812500000,235718750000,818782051,868333334⟩ :=
  ⟨26,by decide +kernel,Bounded000.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨235718750000,237625000000,769230769,868333334⟩ :=
  ⟨26,by decide +kernel,Bounded000.l6⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 33) (.leaf 35))) ((.splitY (.leaf 33) (.leaf 35))))) ((.splitK ((.splitY (.leaf 33) (.leaf 35))) (.leaf 35))))
def box : Box := ⟨230000000000,237625000000,769230769,868333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,l6⟩⟩

end Borcea.ExteriorReplay.BoundedTree000

namespace Borcea.ExteriorReplay.BoundedTree001
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨237625000000,239531250000,769230769,868333334⟩ :=
  ⟨26,by decide +kernel,Bounded001.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨239531250000,241437500000,769230769,868333334⟩ :=
  ⟨27,by decide +kernel,Bounded001.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨241437500000,243343750000,769230769,868333334⟩ :=
  ⟨27,by decide +kernel,Bounded001.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨243343750000,245250000000,769230769,868333334⟩ :=
  ⟨27,by decide +kernel,Bounded001.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 35) (.leaf 35))) ((.splitK (.leaf 35) (.leaf 35))))
def box : Box := ⟨237625000000,245250000000,769230769,868333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree001

namespace Borcea.ExteriorReplay.BoundedTree002
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨245250000000,247156250000,769230769,868333334⟩ :=
  ⟨27,by decide +kernel,Bounded002.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨247156250000,249062500000,769230769,868333334⟩ :=
  ⟨27,by decide +kernel,Bounded002.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨249062500000,250968750000,769230769,868333334⟩ :=
  ⟨28,by decide +kernel,Bounded002.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨250968750000,252875000000,769230769,868333334⟩ :=
  ⟨28,by decide +kernel,Bounded002.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨252875000000,256687500000,769230769,868333334⟩ :=
  ⟨28,by decide +kernel,Bounded002.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨256687500000,260500000000,769230769,868333334⟩ :=
  ⟨28,by decide +kernel,Bounded002.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 35) (.leaf 35))) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitK (.leaf 35) (.leaf 35))))
def box : Box := ⟨245250000000,260500000000,769230769,868333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree002

namespace Borcea.ExteriorReplay.BoundedTree003
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨260500000000,264312500000,769230769,869615384⟩ :=
  ⟨29,by decide +kernel,Bounded003.l0⟩

def tree : Tree := .leaf 35
def box : Box := ⟨260500000000,264312500000,769230769,869615384⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree003

namespace Borcea.ExteriorReplay.BoundedTree004
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨260500000000,262406250000,869615384,919807692⟩ :=
  ⟨29,by decide +kernel,Bounded004.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨260500000000,261453125000,919807692,944903846⟩ :=
  ⟨29,by decide +kernel,Bounded004.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨260500000000,261453125000,944903846,970000000⟩ :=
  ⟨28,by decide +kernel,Bounded004.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨261453125000,262406250000,919807692,944903846⟩ :=
  ⟨29,by decide +kernel,Bounded004.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨261453125000,262406250000,944903846,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded004.l4⟩

def tree : Tree := (.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) (.leaf 36))) ((.splitY (.leaf 35) (.leaf 36))))))
def box : Box := ⟨260500000000,262406250000,869615384,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree004

namespace Borcea.ExteriorReplay.BoundedTree005
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨262406250000,264312500000,869615384,919807692⟩ :=
  ⟨29,by decide +kernel,Bounded005.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨262406250000,263359375000,919807692,944903846⟩ :=
  ⟨29,by decide +kernel,Bounded005.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨262406250000,263359375000,944903846,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded005.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨263359375000,264312500000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded005.l3⟩

def tree : Tree := (.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) (.leaf 36))) (.leaf 36))))
def box : Box := ⟨262406250000,264312500000,869615384,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree005

namespace Borcea.ExteriorReplay.BoundedTree006
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨264312500000,268125000000,769230769,869615384⟩ :=
  ⟨29,by decide +kernel,Bounded006.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨264312500000,266218750000,869615384,919807692⟩ :=
  ⟨29,by decide +kernel,Bounded006.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨264312500000,265265625000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded006.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨265265625000,266218750000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded006.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨266218750000,268125000000,869615384,919807692⟩ :=
  ⟨29,by decide +kernel,Bounded006.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨266218750000,267171875000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded006.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨267171875000,268125000000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded006.l6⟩

def tree : Tree := (.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 36) (.leaf 36))))) ((.splitY (.leaf 35) ((.splitK (.leaf 36) (.leaf 36))))))))
def box : Box := ⟨264312500000,268125000000,769230769,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree006

namespace Borcea.ExteriorReplay.BoundedTree007
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨268125000000,271937500000,769230769,869615384⟩ :=
  ⟨29,by decide +kernel,Bounded007.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨268125000000,270031250000,869615384,919807692⟩ :=
  ⟨29,by decide +kernel,Bounded007.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨268125000000,269078125000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded007.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨269078125000,270031250000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded007.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨270031250000,271937500000,869615384,919807692⟩ :=
  ⟨29,by decide +kernel,Bounded007.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨270031250000,270984375000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded007.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨270984375000,271937500000,919807692,970000000⟩ :=
  ⟨29,by decide +kernel,Bounded007.l6⟩

def tree : Tree := (.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 36) (.leaf 36))))) ((.splitY (.leaf 35) ((.splitK (.leaf 36) (.leaf 36))))))))
def box : Box := ⟨268125000000,271937500000,769230769,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree007
