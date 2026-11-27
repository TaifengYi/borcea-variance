import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded136
import Borcea.EndpointArchiveReplay.Bounded137
import Borcea.EndpointArchiveReplay.Bounded138
import Borcea.EndpointArchiveReplay.Bounded139
import Borcea.EndpointArchiveReplay.Bounded140
import Borcea.EndpointArchiveReplay.Bounded141
import Borcea.EndpointArchiveReplay.Bounded142
import Borcea.EndpointArchiveReplay.Bounded143

namespace Borcea.ExteriorReplay.BoundedTree136
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨358250000000,359812500000,1197307692,1268653846⟩ :=
  ⟨37,by decide +kernel,Bounded136.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨359812500000,361375000000,1197307692,1268653846⟩ :=
  ⟨37,by decide +kernel,Bounded136.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨358250000000,361375000000,1197307692,1268653846⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree136

namespace Borcea.ExteriorReplay.BoundedTree137
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨358250000000,359812500000,1268653846,1304326923⟩ :=
  ⟨37,by decide +kernel,Bounded137.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨358250000000,359031250000,1304326923,1322163461⟩ :=
  ⟨37,by decide +kernel,Bounded137.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨358250000000,359031250000,1322163461,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded137.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨359031250000,359812500000,1304326923,1322163461⟩ :=
  ⟨37,by decide +kernel,Bounded137.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨359031250000,359812500000,1322163461,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded137.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨359812500000,361375000000,1268653846,1304326923⟩ :=
  ⟨37,by decide +kernel,Bounded137.l5⟩

private theorem l6 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨359812500000,360593750000,1304326923,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded137.l6⟩

private theorem l7 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨360593750000,361375000000,1304326923,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded137.l7⟩

def tree : Tree := (.splitK ((.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨358250000000,361375000000,1268653846,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree137

namespace Borcea.ExteriorReplay.BoundedTree138
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨361375000000,364500000000,1197307692,1268653846⟩ :=
  ⟨37,by decide +kernel,Bounded138.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨361375000000,362937500000,1268653846,1304326923⟩ :=
  ⟨37,by decide +kernel,Bounded138.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨361375000000,362156250000,1304326923,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded138.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨362156250000,362937500000,1304326923,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded138.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨362937500000,364500000000,1268653846,1304326923⟩ :=
  ⟨37,by decide +kernel,Bounded138.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨362937500000,363718750000,1304326923,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded138.l5⟩

private theorem l6 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨363718750000,364500000000,1304326923,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded138.l6⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨361375000000,364500000000,1197307692,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree138

namespace Borcea.ExteriorReplay.BoundedTree139
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨364500000000,367625000000,1054615384,1197307692⟩ :=
  ⟨38,by decide +kernel,Bounded139.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨367625000000,370750000000,1054615384,1197307692⟩ :=
  ⟨38,by decide +kernel,Bounded139.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨364500000000,370750000000,1054615384,1197307692⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree139

namespace Borcea.ExteriorReplay.BoundedTree140
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨364500000000,367625000000,1197307692,1268653846⟩ :=
  ⟨38,by decide +kernel,Bounded140.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨364500000000,366062500000,1268653846,1304326923⟩ :=
  ⟨38,by decide +kernel,Bounded140.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨364500000000,365281250000,1304326923,1340000000⟩ :=
  ⟨37,by decide +kernel,Bounded140.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨365281250000,366062500000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded140.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨366062500000,367625000000,1268653846,1304326923⟩ :=
  ⟨38,by decide +kernel,Bounded140.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨366062500000,366843750000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded140.l5⟩

private theorem l6 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨366843750000,367625000000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded140.l6⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨364500000000,367625000000,1197307692,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree140

namespace Borcea.ExteriorReplay.BoundedTree141
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨367625000000,370750000000,1197307692,1268653846⟩ :=
  ⟨38,by decide +kernel,Bounded141.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨367625000000,369187500000,1268653846,1304326923⟩ :=
  ⟨38,by decide +kernel,Bounded141.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 40) ⟨367625000000,369187500000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded141.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨369187500000,370750000000,1268653846,1304326923⟩ :=
  ⟨38,by decide +kernel,Bounded141.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨369187500000,370750000000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded141.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 38) (.leaf 40))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨367625000000,370750000000,1197307692,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree141

namespace Borcea.ExteriorReplay.BoundedTree142
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨370750000000,373875000000,1054615384,1197307692⟩ :=
  ⟨39,by decide +kernel,Bounded142.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨373875000000,377000000000,1054615384,1197307692⟩ :=
  ⟨39,by decide +kernel,Bounded142.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨370750000000,377000000000,1054615384,1197307692⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree142

namespace Borcea.ExteriorReplay.BoundedTree143
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨370750000000,373875000000,1197307692,1268653846⟩ :=
  ⟨38,by decide +kernel,Bounded143.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨370750000000,372312500000,1268653846,1304326923⟩ :=
  ⟨38,by decide +kernel,Bounded143.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨370750000000,372312500000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded143.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨372312500000,373875000000,1268653846,1304326923⟩ :=
  ⟨38,by decide +kernel,Bounded143.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨372312500000,373875000000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded143.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨370750000000,373875000000,1197307692,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree143
