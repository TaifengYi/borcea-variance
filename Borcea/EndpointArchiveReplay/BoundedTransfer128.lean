import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded128
import Borcea.EndpointArchiveReplay.Bounded129
import Borcea.EndpointArchiveReplay.Bounded130
import Borcea.EndpointArchiveReplay.Bounded131
import Borcea.EndpointArchiveReplay.Bounded132
import Borcea.EndpointArchiveReplay.Bounded133
import Borcea.EndpointArchiveReplay.Bounded134
import Borcea.EndpointArchiveReplay.Bounded135

namespace Borcea.ExteriorReplay.BoundedTree128
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨352000000000,355125000000,1054615384,1197307692⟩ :=
  ⟨37,by decide +kernel,Bounded128.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨355125000000,358250000000,1054615384,1197307692⟩ :=
  ⟨37,by decide +kernel,Bounded128.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨352000000000,358250000000,1054615384,1197307692⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree128

namespace Borcea.ExteriorReplay.BoundedTree129
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨352000000000,353562500000,1197307692,1268653846⟩ :=
  ⟨37,by decide +kernel,Bounded129.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨353562500000,355125000000,1197307692,1268653846⟩ :=
  ⟨37,by decide +kernel,Bounded129.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨352000000000,355125000000,1197307692,1268653846⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree129

namespace Borcea.ExteriorReplay.BoundedTree130
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨352000000000,353562500000,1268653846,1304326923⟩ :=
  ⟨36,by decide +kernel,Bounded130.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨352000000000,352781250000,1304326923,1322163461⟩ :=
  ⟨36,by decide +kernel,Bounded130.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨352000000000,352390625000,1322163461,1340000000⟩ :=
  ⟨36,by decide +kernel,Bounded130.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨352390625000,352781250000,1322163461,1340000000⟩ :=
  ⟨36,by decide +kernel,Bounded130.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨352781250000,353562500000,1304326923,1322163461⟩ :=
  ⟨36,by decide +kernel,Bounded130.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨352781250000,353171875000,1322163461,1340000000⟩ :=
  ⟨36,by decide +kernel,Bounded130.l5⟩

private theorem l6 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨353171875000,353562500000,1322163461,1340000000⟩ :=
  ⟨36,by decide +kernel,Bounded130.l6⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨352000000000,353562500000,1268653846,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree130

namespace Borcea.ExteriorReplay.BoundedTree131
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨353562500000,355125000000,1268653846,1304326923⟩ :=
  ⟨36,by decide +kernel,Bounded131.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨353562500000,354343750000,1304326923,1322163461⟩ :=
  ⟨36,by decide +kernel,Bounded131.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨353562500000,354343750000,1322163461,1340000000⟩ :=
  ⟨36,by decide +kernel,Bounded131.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨354343750000,355125000000,1304326923,1322163461⟩ :=
  ⟨36,by decide +kernel,Bounded131.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨354343750000,355125000000,1322163461,1340000000⟩ :=
  ⟨36,by decide +kernel,Bounded131.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨353562500000,355125000000,1268653846,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree131

namespace Borcea.ExteriorReplay.BoundedTree132
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨355125000000,356687500000,1197307692,1268653846⟩ :=
  ⟨37,by decide +kernel,Bounded132.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨356687500000,358250000000,1197307692,1268653846⟩ :=
  ⟨37,by decide +kernel,Bounded132.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨355125000000,358250000000,1197307692,1268653846⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree132

namespace Borcea.ExteriorReplay.BoundedTree133
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨355125000000,356687500000,1268653846,1304326923⟩ :=
  ⟨37,by decide +kernel,Bounded133.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨355125000000,355906250000,1304326923,1322163461⟩ :=
  ⟨37,by decide +kernel,Bounded133.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨355125000000,355906250000,1322163461,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded133.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨355906250000,356687500000,1304326923,1322163461⟩ :=
  ⟨37,by decide +kernel,Bounded133.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨355906250000,356687500000,1322163461,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded133.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨355125000000,356687500000,1268653846,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree133

namespace Borcea.ExteriorReplay.BoundedTree134
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨356687500000,358250000000,1268653846,1304326923⟩ :=
  ⟨37,by decide +kernel,Bounded134.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨356687500000,357468750000,1304326923,1322163461⟩ :=
  ⟨37,by decide +kernel,Bounded134.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨356687500000,357468750000,1322163461,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded134.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨357468750000,358250000000,1304326923,1322163461⟩ :=
  ⟨37,by decide +kernel,Bounded134.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨357468750000,358250000000,1322163461,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded134.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨356687500000,358250000000,1268653846,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree134

namespace Borcea.ExteriorReplay.BoundedTree135
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨358250000000,361375000000,1054615384,1197307692⟩ :=
  ⟨37,by decide +kernel,Bounded135.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨361375000000,364500000000,1054615384,1197307692⟩ :=
  ⟨38,by decide +kernel,Bounded135.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨358250000000,364500000000,1054615384,1197307692⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree135
