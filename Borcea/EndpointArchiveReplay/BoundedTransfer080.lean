import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded080
import Borcea.EndpointArchiveReplay.Bounded081
import Borcea.EndpointArchiveReplay.Bounded082
import Borcea.EndpointArchiveReplay.Bounded083
import Borcea.EndpointArchiveReplay.Bounded084
import Borcea.EndpointArchiveReplay.Bounded085
import Borcea.EndpointArchiveReplay.Bounded086
import Borcea.EndpointArchiveReplay.Bounded087

namespace Borcea.ExteriorReplay.BoundedTree080
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨321500000000,325312500000,769230769,945865384⟩ :=
  ⟨35,by decide +kernel,Bounded080.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨325312500000,329125000000,769230769,945865384⟩ :=
  ⟨35,by decide +kernel,Bounded080.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨321500000000,329125000000,769230769,945865384⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree080

namespace Borcea.ExteriorReplay.BoundedTree081
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨321500000000,323406250000,945865384,1034182692⟩ :=
  ⟨34,by decide +kernel,Bounded081.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨323406250000,325312500000,945865384,1034182692⟩ :=
  ⟨34,by decide +kernel,Bounded081.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨321500000000,325312500000,945865384,1034182692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree081

namespace Borcea.ExteriorReplay.BoundedTree082
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨321500000000,322453125000,1034182692,1078341346⟩ :=
  ⟨34,by decide +kernel,Bounded082.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨322453125000,323406250000,1034182692,1078341346⟩ :=
  ⟨34,by decide +kernel,Bounded082.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨321500000000,323406250000,1034182692,1078341346⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree082

namespace Borcea.ExteriorReplay.BoundedTree083
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨321500000000,322453125000,1078341346,1100420673⟩ :=
  ⟨34,by decide +kernel,Bounded083.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨321500000000,321976562500,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded083.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨321500000000,321738281250,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded083.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨321738281250,321976562500,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded083.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨321976562500,322453125000,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded083.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨321976562500,322453125000,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded083.l5⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 38) (.leaf 38))))))
def box : Box := ⟨321500000000,322453125000,1078341346,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree083

namespace Borcea.ExteriorReplay.BoundedTree084
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨322453125000,323406250000,1078341346,1100420673⟩ :=
  ⟨34,by decide +kernel,Bounded084.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨322453125000,322929687500,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded084.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨322453125000,322929687500,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded084.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨322929687500,323406250000,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded084.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨322929687500,323406250000,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded084.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 38))) ((.splitY (.leaf 38) (.leaf 38))))))
def box : Box := ⟨322453125000,323406250000,1078341346,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree084

namespace Borcea.ExteriorReplay.BoundedTree085
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨323406250000,325312500000,1034182692,1078341346⟩ :=
  ⟨34,by decide +kernel,Bounded085.l0⟩

def tree : Tree := .leaf 38
def box : Box := ⟨323406250000,325312500000,1034182692,1078341346⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree085

namespace Borcea.ExteriorReplay.BoundedTree086
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨323406250000,324359375000,1078341346,1100420673⟩ :=
  ⟨34,by decide +kernel,Bounded086.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨323406250000,323882812500,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded086.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨323406250000,323882812500,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded086.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨323882812500,324359375000,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded086.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨323882812500,324359375000,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded086.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 38))) ((.splitY (.leaf 38) (.leaf 38))))))
def box : Box := ⟨323406250000,324359375000,1078341346,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree086

namespace Borcea.ExteriorReplay.BoundedTree087
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨324359375000,325312500000,1078341346,1100420673⟩ :=
  ⟨34,by decide +kernel,Bounded087.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨324359375000,324835937500,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded087.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨324359375000,324835937500,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded087.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨324835937500,325312500000,1100420673,1111460336⟩ :=
  ⟨34,by decide +kernel,Bounded087.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨324835937500,325312500000,1111460336,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded087.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 38))) ((.splitY (.leaf 38) (.leaf 38))))))
def box : Box := ⟨324359375000,325312500000,1078341346,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree087
