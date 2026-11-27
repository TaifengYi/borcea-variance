import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded112
import Borcea.EndpointArchiveReplay.Bounded113
import Borcea.EndpointArchiveReplay.Bounded114
import Borcea.EndpointArchiveReplay.Bounded115
import Borcea.EndpointArchiveReplay.Bounded116
import Borcea.EndpointArchiveReplay.Bounded117
import Borcea.EndpointArchiveReplay.Bounded118
import Borcea.EndpointArchiveReplay.Bounded119

namespace Borcea.ExteriorReplay.BoundedTree112
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344851562500,345328125000,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded112.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344851562500,345089843750,1160705128,1167019231⟩ :=
  ⟨36,by decide +kernel,Bounded112.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344851562500,345089843750,1167019231,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded112.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345089843750,345328125000,1160705128,1167019231⟩ :=
  ⟨36,by decide +kernel,Bounded112.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345089843750,345328125000,1167019231,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded112.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨344851562500,345328125000,1148076923,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree112

namespace Borcea.ExteriorReplay.BoundedTree113
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345328125000,346281250000,1122820513,1148076923⟩ :=
  ⟨36,by decide +kernel,Bounded113.l0⟩

def tree : Tree := .leaf 39
def box : Box := ⟨345328125000,346281250000,1122820513,1148076923⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree113

namespace Borcea.ExteriorReplay.BoundedTree114
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345328125000,345804687500,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded114.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345328125000,345566406250,1160705128,1167019231⟩ :=
  ⟨36,by decide +kernel,Bounded114.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345328125000,345566406250,1167019231,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded114.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345566406250,345804687500,1160705128,1167019231⟩ :=
  ⟨36,by decide +kernel,Bounded114.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345566406250,345804687500,1167019231,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded114.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨345328125000,345804687500,1148076923,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree114

namespace Borcea.ExteriorReplay.BoundedTree115
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345804687500,346281250000,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded115.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345804687500,346042968750,1160705128,1167019231⟩ :=
  ⟨36,by decide +kernel,Bounded115.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨345804687500,346042968750,1167019231,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded115.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨346042968750,346281250000,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded115.l3⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) (.leaf 39))))
def box : Box := ⟨345804687500,346281250000,1148076923,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree115

namespace Borcea.ExteriorReplay.BoundedTree116
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨346281250000,347234375000,1072307692,1122820513⟩ :=
  ⟨36,by decide +kernel,Bounded116.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨347234375000,348187500000,1072307692,1122820513⟩ :=
  ⟨37,by decide +kernel,Bounded116.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨346281250000,348187500000,1072307692,1122820513⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree116

namespace Borcea.ExteriorReplay.BoundedTree117
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨346281250000,347234375000,1122820513,1148076923⟩ :=
  ⟨36,by decide +kernel,Bounded117.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨346281250000,346757812500,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded117.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨346281250000,346519531250,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded117.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨346519531250,346757812500,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded117.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨346757812500,347234375000,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded117.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨346757812500,346996093750,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded117.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨346996093750,347234375000,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded117.l6⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨346281250000,347234375000,1122820513,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree117

namespace Borcea.ExteriorReplay.BoundedTree118
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨347234375000,348187500000,1122820513,1148076923⟩ :=
  ⟨36,by decide +kernel,Bounded118.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨347234375000,347710937500,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded118.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨347234375000,347472656250,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded118.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨347472656250,347710937500,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded118.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨347710937500,348187500000,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded118.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨347710937500,347949218750,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded118.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨347949218750,348187500000,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded118.l6⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨347234375000,348187500000,1122820513,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree118

namespace Borcea.ExteriorReplay.BoundedTree119
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨348187500000,350093750000,971282051,1072307692⟩ :=
  ⟨37,by decide +kernel,Bounded119.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨350093750000,352000000000,971282051,1072307692⟩ :=
  ⟨37,by decide +kernel,Bounded119.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨348187500000,352000000000,971282051,1072307692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree119
