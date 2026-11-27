import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded152
import Borcea.EndpointArchiveReplay.Bounded153
import Borcea.EndpointArchiveReplay.Bounded154
import Borcea.EndpointArchiveReplay.Bounded155
import Borcea.EndpointArchiveReplay.Bounded156
import Borcea.EndpointArchiveReplay.Bounded157
import Borcea.EndpointArchiveReplay.Bounded158
import Borcea.EndpointArchiveReplay.Bounded159

namespace Borcea.ExteriorReplay.BoundedTree152
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨402000000000,406289062500,1283088942,1368731971⟩ :=
  ⟨41,by decide +kernel,Bounded152.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨402000000000,404144531250,1368731971,1411553485⟩ :=
  ⟨41,by decide +kernel,Bounded152.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨402000000000,404144531250,1411553485,1454375000⟩ :=
  ⟨41,by decide +kernel,Bounded152.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨404144531250,406289062500,1368731971,1411553485⟩ :=
  ⟨41,by decide +kernel,Bounded152.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨404144531250,406289062500,1411553485,1454375000⟩ :=
  ⟨41,by decide +kernel,Bounded152.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨402000000000,406289062500,1283088942,1454375000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree152

namespace Borcea.ExteriorReplay.BoundedTree153
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨406289062500,410578125000,1283088942,1368731971⟩ :=
  ⟨41,by decide +kernel,Bounded153.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨406289062500,408433593750,1368731971,1411553485⟩ :=
  ⟨41,by decide +kernel,Bounded153.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨406289062500,408433593750,1411553485,1454375000⟩ :=
  ⟨41,by decide +kernel,Bounded153.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨408433593750,410578125000,1368731971,1411553485⟩ :=
  ⟨41,by decide +kernel,Bounded153.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨408433593750,410578125000,1411553485,1454375000⟩ :=
  ⟨41,by decide +kernel,Bounded153.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨406289062500,410578125000,1283088942,1454375000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree153

namespace Borcea.ExteriorReplay.BoundedTree154
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨410578125000,414867187500,1111802884,1283088942⟩ :=
  ⟨42,by decide +kernel,Bounded154.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨414867187500,419156250000,1111802884,1283088942⟩ :=
  ⟨43,by decide +kernel,Bounded154.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨410578125000,419156250000,1111802884,1283088942⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree154

namespace Borcea.ExteriorReplay.BoundedTree155
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨410578125000,414867187500,1283088942,1368731971⟩ :=
  ⟨42,by decide +kernel,Bounded155.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨410578125000,412722656250,1368731971,1411553485⟩ :=
  ⟨42,by decide +kernel,Bounded155.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨410578125000,412722656250,1411553485,1454375000⟩ :=
  ⟨41,by decide +kernel,Bounded155.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨412722656250,414867187500,1368731971,1454375000⟩ :=
  ⟨42,by decide +kernel,Bounded155.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨414867187500,419156250000,1283088942,1368731971⟩ :=
  ⟨42,by decide +kernel,Bounded155.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨414867187500,417011718750,1368731971,1454375000⟩ :=
  ⟨42,by decide +kernel,Bounded155.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨417011718750,419156250000,1368731971,1454375000⟩ :=
  ⟨42,by decide +kernel,Bounded155.l6⟩

def tree : Tree := (.splitK ((.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) (.leaf 40))))) ((.splitY (.leaf 38) ((.splitK (.leaf 40) (.leaf 39))))))
def box : Box := ⟨410578125000,419156250000,1283088942,1454375000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree155

namespace Borcea.ExteriorReplay.BoundedTree156
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨419156250000,427734375000,769230769,1111802884⟩ :=
  ⟨44,by decide +kernel,Bounded156.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨427734375000,436312500000,769230769,1111802884⟩ :=
  ⟨45,by decide +kernel,Bounded156.l1⟩

def tree : Tree := (.splitK (.leaf 34) (.leaf 34))
def box : Box := ⟨419156250000,436312500000,769230769,1111802884⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree156

namespace Borcea.ExteriorReplay.BoundedTree157
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨419156250000,423445312500,1111802884,1283088942⟩ :=
  ⟨43,by decide +kernel,Bounded157.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨423445312500,427734375000,1111802884,1283088942⟩ :=
  ⟨43,by decide +kernel,Bounded157.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨419156250000,423445312500,1283088942,1368731971⟩ :=
  ⟨43,by decide +kernel,Bounded157.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨419156250000,421300781250,1368731971,1454375000⟩ :=
  ⟨42,by decide +kernel,Bounded157.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨421300781250,423445312500,1368731971,1454375000⟩ :=
  ⟨42,by decide +kernel,Bounded157.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨423445312500,427734375000,1283088942,1368731971⟩ :=
  ⟨43,by decide +kernel,Bounded157.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨423445312500,425589843750,1368731971,1454375000⟩ :=
  ⟨43,by decide +kernel,Bounded157.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨425589843750,427734375000,1368731971,1454375000⟩ :=
  ⟨43,by decide +kernel,Bounded157.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 38) (.leaf 38))) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨419156250000,427734375000,1111802884,1454375000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree157

namespace Borcea.ExteriorReplay.BoundedTree158
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨427734375000,436312500000,1111802884,1283088942⟩ :=
  ⟨44,by decide +kernel,Bounded158.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨427734375000,432023437500,1283088942,1368731971⟩ :=
  ⟨43,by decide +kernel,Bounded158.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨427734375000,429878906250,1368731971,1454375000⟩ :=
  ⟨43,by decide +kernel,Bounded158.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨429878906250,432023437500,1368731971,1454375000⟩ :=
  ⟨43,by decide +kernel,Bounded158.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨432023437500,436312500000,1283088942,1368731971⟩ :=
  ⟨43,by decide +kernel,Bounded158.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨432023437500,434167968750,1368731971,1454375000⟩ :=
  ⟨43,by decide +kernel,Bounded158.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨434167968750,436312500000,1368731971,1454375000⟩ :=
  ⟨43,by decide +kernel,Bounded158.l6⟩

def tree : Tree := (.splitY (.leaf 36) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 40) ((.splitK (.leaf 40) (.leaf 40))))))))
def box : Box := ⟨427734375000,436312500000,1111802884,1454375000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree158

namespace Borcea.ExteriorReplay.BoundedTree159
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 30) ⟨436312500000,453468750000,769230769,969110576⟩ :=
  ⟨47,by decide +kernel,Bounded159.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨436312500000,444890625000,969110576,1168990384⟩ :=
  ⟨46,by decide +kernel,Bounded159.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨444890625000,453468750000,969110576,1168990384⟩ :=
  ⟨47,by decide +kernel,Bounded159.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 29) ⟨453468750000,470625000000,769230769,969110576⟩ :=
  ⟨49,by decide +kernel,Bounded159.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨453468750000,462046875000,969110576,1168990384⟩ :=
  ⟨47,by decide +kernel,Bounded159.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 31) ⟨462046875000,470625000000,969110576,1168990384⟩ :=
  ⟨48,by decide +kernel,Bounded159.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 30) ((.splitK (.leaf 32) (.leaf 32))))) ((.splitY (.leaf 29) ((.splitK (.leaf 32) (.leaf 31))))))
def box : Box := ⟨436312500000,470625000000,769230769,1168990384⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree159
