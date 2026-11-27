import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded056
import Borcea.EndpointArchiveReplay.Bounded057
import Borcea.EndpointArchiveReplay.Bounded058
import Borcea.EndpointArchiveReplay.Bounded059
import Borcea.EndpointArchiveReplay.Bounded060
import Borcea.EndpointArchiveReplay.Bounded061
import Borcea.EndpointArchiveReplay.Bounded062
import Borcea.EndpointArchiveReplay.Bounded063

namespace Borcea.ExteriorReplay.BoundedTree056
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294335937500,294812500000,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded056.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294335937500,294574218750,1062215545,1066941106⟩ :=
  ⟨32,by decide +kernel,Bounded056.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294335937500,294574218750,1066941106,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded056.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294574218750,294812500000,1062215545,1066941106⟩ :=
  ⟨32,by decide +kernel,Bounded056.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294574218750,294812500000,1066941106,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded056.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨294335937500,294812500000,1052764423,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree056

namespace Borcea.ExteriorReplay.BoundedTree057
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294812500000,296718750000,920448718,996057692⟩ :=
  ⟨32,by decide +kernel,Bounded057.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296718750000,298625000000,920448718,996057692⟩ :=
  ⟨32,by decide +kernel,Bounded057.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨294812500000,298625000000,920448718,996057692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree057

namespace Borcea.ExteriorReplay.BoundedTree058
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294812500000,295765625000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded058.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295765625000,296718750000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded058.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨294812500000,296718750000,996057692,1033862179⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree058

namespace Borcea.ExteriorReplay.BoundedTree059
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294812500000,295765625000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded059.l0⟩

def tree : Tree := .leaf 37
def box : Box := ⟨294812500000,295765625000,1033862179,1052764423⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree059

namespace Borcea.ExteriorReplay.BoundedTree060
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294812500000,295289062500,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded060.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294812500000,295050781250,1062215545,1066941106⟩ :=
  ⟨32,by decide +kernel,Bounded060.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294812500000,295050781250,1066941106,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded060.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295050781250,295289062500,1062215545,1066941106⟩ :=
  ⟨32,by decide +kernel,Bounded060.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295050781250,295289062500,1066941106,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded060.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295289062500,295765625000,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded060.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295289062500,295527343750,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded060.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295527343750,295765625000,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded060.l7⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))
def box : Box := ⟨294812500000,295765625000,1052764423,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree060

namespace Borcea.ExteriorReplay.BoundedTree061
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295765625000,296718750000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded061.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295765625000,296242187500,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded061.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨295765625000,296003906250,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded061.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296003906250,296242187500,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded061.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296242187500,296718750000,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded061.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296242187500,296480468750,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded061.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296480468750,296718750000,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded061.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨295765625000,296718750000,1033862179,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree061

namespace Borcea.ExteriorReplay.BoundedTree062
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296718750000,297671875000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded062.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨297671875000,298625000000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded062.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨296718750000,298625000000,996057692,1033862179⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree062

namespace Borcea.ExteriorReplay.BoundedTree063
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296718750000,297671875000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded063.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296718750000,297195312500,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded063.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296718750000,296957031250,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded063.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨296957031250,297195312500,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded063.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨297195312500,297671875000,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded063.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨297195312500,297433593750,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded063.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨297433593750,297671875000,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded063.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨296718750000,297671875000,1033862179,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree063
