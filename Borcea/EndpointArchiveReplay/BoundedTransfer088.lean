import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded088
import Borcea.EndpointArchiveReplay.Bounded089
import Borcea.EndpointArchiveReplay.Bounded090
import Borcea.EndpointArchiveReplay.Bounded091
import Borcea.EndpointArchiveReplay.Bounded092
import Borcea.EndpointArchiveReplay.Bounded093
import Borcea.EndpointArchiveReplay.Bounded094
import Borcea.EndpointArchiveReplay.Bounded095

namespace Borcea.ExteriorReplay.BoundedTree088
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨325312500000,327218750000,945865384,1034182692⟩ :=
  ⟨35,by decide +kernel,Bounded088.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨327218750000,329125000000,945865384,1034182692⟩ :=
  ⟨35,by decide +kernel,Bounded088.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨325312500000,329125000000,945865384,1034182692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree088

namespace Borcea.ExteriorReplay.BoundedTree089
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨325312500000,327218750000,1034182692,1078341346⟩ :=
  ⟨34,by decide +kernel,Bounded089.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨325312500000,326265625000,1078341346,1100420673⟩ :=
  ⟨34,by decide +kernel,Bounded089.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨325312500000,325789062500,1100420673,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded089.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨325789062500,326265625000,1100420673,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded089.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨326265625000,327218750000,1078341346,1100420673⟩ :=
  ⟨34,by decide +kernel,Bounded089.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨326265625000,326742187500,1100420673,1122500000⟩ :=
  ⟨34,by decide +kernel,Bounded089.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨326742187500,327218750000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded089.l6⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))))))
def box : Box := ⟨325312500000,327218750000,1034182692,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree089

namespace Borcea.ExteriorReplay.BoundedTree090
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨327218750000,329125000000,1034182692,1078341346⟩ :=
  ⟨35,by decide +kernel,Bounded090.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨327218750000,328171875000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded090.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨327218750000,327695312500,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded090.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨327695312500,328171875000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded090.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨328171875000,329125000000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded090.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨328171875000,328648437500,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded090.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨328648437500,329125000000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded090.l6⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))))))
def box : Box := ⟨327218750000,329125000000,1034182692,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree090

namespace Borcea.ExteriorReplay.BoundedTree091
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨329125000000,332937500000,769230769,945865384⟩ :=
  ⟨35,by decide +kernel,Bounded091.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨332937500000,336750000000,769230769,945865384⟩ :=
  ⟨36,by decide +kernel,Bounded091.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 35))
def box : Box := ⟨329125000000,336750000000,769230769,945865384⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree091

namespace Borcea.ExteriorReplay.BoundedTree092
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨329125000000,331031250000,945865384,1034182692⟩ :=
  ⟨35,by decide +kernel,Bounded092.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨331031250000,332937500000,945865384,1034182692⟩ :=
  ⟨35,by decide +kernel,Bounded092.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 36))
def box : Box := ⟨329125000000,332937500000,945865384,1034182692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree092

namespace Borcea.ExteriorReplay.BoundedTree093
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨329125000000,331031250000,1034182692,1078341346⟩ :=
  ⟨35,by decide +kernel,Bounded093.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨329125000000,330078125000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded093.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨329125000000,330078125000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded093.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨330078125000,331031250000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded093.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨330078125000,331031250000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded093.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 38))) ((.splitY (.leaf 38) (.leaf 38))))))
def box : Box := ⟨329125000000,331031250000,1034182692,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree093

namespace Borcea.ExteriorReplay.BoundedTree094
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨331031250000,332937500000,1034182692,1078341346⟩ :=
  ⟨35,by decide +kernel,Bounded094.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨331031250000,331984375000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded094.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨331031250000,331984375000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded094.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨331984375000,332937500000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded094.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨331984375000,332937500000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded094.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))))
def box : Box := ⟨331031250000,332937500000,1034182692,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree094

namespace Borcea.ExteriorReplay.BoundedTree095
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨332937500000,336750000000,945865384,1034182692⟩ :=
  ⟨35,by decide +kernel,Bounded095.l0⟩

def tree : Tree := .leaf 38
def box : Box := ⟨332937500000,336750000000,945865384,1034182692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree095
