import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded064
import Borcea.EndpointArchiveReplay.Bounded065
import Borcea.EndpointArchiveReplay.Bounded066
import Borcea.EndpointArchiveReplay.Bounded067
import Borcea.EndpointArchiveReplay.Bounded068
import Borcea.EndpointArchiveReplay.Bounded069
import Borcea.EndpointArchiveReplay.Bounded070
import Borcea.EndpointArchiveReplay.Bounded071

namespace Borcea.ExteriorReplay.BoundedTree064
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨297671875000,298625000000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded064.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨297671875000,298148437500,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded064.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨297671875000,298148437500,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded064.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨298148437500,298625000000,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded064.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨298148437500,298625000000,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded064.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))))
def box : Box := ⟨297671875000,298625000000,1033862179,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree064

namespace Borcea.ExteriorReplay.BoundedTree065
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨298625000000,302437500000,769230769,920448718⟩ :=
  ⟨32,by decide +kernel,Bounded065.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨302437500000,306250000000,769230769,920448718⟩ :=
  ⟨33,by decide +kernel,Bounded065.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨298625000000,306250000000,769230769,920448718⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree065

namespace Borcea.ExteriorReplay.BoundedTree066
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨298625000000,300531250000,920448718,996057692⟩ :=
  ⟨32,by decide +kernel,Bounded066.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨300531250000,302437500000,920448718,996057692⟩ :=
  ⟨32,by decide +kernel,Bounded066.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨298625000000,302437500000,920448718,996057692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree066

namespace Borcea.ExteriorReplay.BoundedTree067
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨298625000000,300531250000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded067.l0⟩

def tree : Tree := .leaf 37
def box : Box := ⟨298625000000,300531250000,996057692,1033862179⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree067

namespace Borcea.ExteriorReplay.BoundedTree068
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨298625000000,299578125000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded068.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨298625000000,299101562500,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded068.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨298625000000,299101562500,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded068.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨299101562500,299578125000,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded068.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨299101562500,299578125000,1062215545,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded068.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨299578125000,300531250000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded068.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨299578125000,300054687500,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded068.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨300054687500,300531250000,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded068.l7⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 37))))))) ((.splitY (.leaf 37) ((.splitK (.leaf 38) (.leaf 38))))))
def box : Box := ⟨298625000000,300531250000,1033862179,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree068

namespace Borcea.ExteriorReplay.BoundedTree069
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨300531250000,302437500000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded069.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨300531250000,301484375000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded069.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨300531250000,301007812500,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded069.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨301007812500,301484375000,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded069.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨301484375000,302437500000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded069.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨301484375000,301960937500,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded069.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨301960937500,302437500000,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded069.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨300531250000,302437500000,996057692,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree069

namespace Borcea.ExteriorReplay.BoundedTree070
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨302437500000,304343750000,920448718,996057692⟩ :=
  ⟨33,by decide +kernel,Bounded070.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨304343750000,306250000000,920448718,996057692⟩ :=
  ⟨33,by decide +kernel,Bounded070.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨302437500000,306250000000,920448718,996057692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree070

namespace Borcea.ExteriorReplay.BoundedTree071
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨302437500000,304343750000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded071.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨302437500000,303390625000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded071.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨302437500000,302914062500,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded071.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨302914062500,303390625000,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded071.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨303390625000,304343750000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded071.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨303390625000,303867187500,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded071.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨303867187500,304343750000,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded071.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨302437500000,304343750000,996057692,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree071
