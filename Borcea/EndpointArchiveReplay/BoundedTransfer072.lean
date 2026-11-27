import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded072
import Borcea.EndpointArchiveReplay.Bounded073
import Borcea.EndpointArchiveReplay.Bounded074
import Borcea.EndpointArchiveReplay.Bounded075
import Borcea.EndpointArchiveReplay.Bounded076
import Borcea.EndpointArchiveReplay.Bounded077
import Borcea.EndpointArchiveReplay.Bounded078
import Borcea.EndpointArchiveReplay.Bounded079

namespace Borcea.ExteriorReplay.BoundedTree072
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨304343750000,306250000000,996057692,1033862179⟩ :=
  ⟨33,by decide +kernel,Bounded072.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨304343750000,305296875000,1033862179,1052764423⟩ :=
  ⟨33,by decide +kernel,Bounded072.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨304343750000,305296875000,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded072.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨305296875000,306250000000,1033862179,1052764423⟩ :=
  ⟨33,by decide +kernel,Bounded072.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨305296875000,306250000000,1052764423,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded072.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))))
def box : Box := ⟨304343750000,306250000000,996057692,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree072

namespace Borcea.ExteriorReplay.BoundedTree073
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨306250000000,310062500000,769230769,920448718⟩ :=
  ⟨33,by decide +kernel,Bounded073.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨310062500000,313875000000,769230769,920448718⟩ :=
  ⟨34,by decide +kernel,Bounded073.l1⟩

def tree : Tree := (.splitK (.leaf 35) (.leaf 35))
def box : Box := ⟨306250000000,313875000000,769230769,920448718⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree073

namespace Borcea.ExteriorReplay.BoundedTree074
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨306250000000,308156250000,920448718,996057692⟩ :=
  ⟨33,by decide +kernel,Bounded074.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨308156250000,310062500000,920448718,996057692⟩ :=
  ⟨33,by decide +kernel,Bounded074.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨306250000000,310062500000,920448718,996057692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree074

namespace Borcea.ExteriorReplay.BoundedTree075
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨306250000000,308156250000,996057692,1033862179⟩ :=
  ⟨33,by decide +kernel,Bounded075.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨306250000000,307203125000,1033862179,1052764423⟩ :=
  ⟨33,by decide +kernel,Bounded075.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨306250000000,307203125000,1052764423,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded075.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨307203125000,308156250000,1033862179,1052764423⟩ :=
  ⟨33,by decide +kernel,Bounded075.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨307203125000,308156250000,1052764423,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded075.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨308156250000,310062500000,996057692,1033862179⟩ :=
  ⟨33,by decide +kernel,Bounded075.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨308156250000,309109375000,1033862179,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded075.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨309109375000,310062500000,1033862179,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded075.l7⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 37))))))) ((.splitY (.leaf 37) ((.splitK (.leaf 38) (.leaf 38))))))
def box : Box := ⟨306250000000,310062500000,996057692,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree075

namespace Borcea.ExteriorReplay.BoundedTree076
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨310062500000,313875000000,920448718,996057692⟩ :=
  ⟨33,by decide +kernel,Bounded076.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨310062500000,311968750000,996057692,1033862179⟩ :=
  ⟨33,by decide +kernel,Bounded076.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨310062500000,311015625000,1033862179,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded076.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨311015625000,311968750000,1033862179,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded076.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨311968750000,313875000000,996057692,1033862179⟩ :=
  ⟨33,by decide +kernel,Bounded076.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨311968750000,312921875000,1033862179,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded076.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨312921875000,313875000000,1033862179,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded076.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨310062500000,313875000000,920448718,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree076

namespace Borcea.ExteriorReplay.BoundedTree077
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨313875000000,317687500000,769230769,920448718⟩ :=
  ⟨34,by decide +kernel,Bounded077.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨317687500000,321500000000,769230769,920448718⟩ :=
  ⟨34,by decide +kernel,Bounded077.l1⟩

def tree : Tree := (.splitK (.leaf 35) (.leaf 35))
def box : Box := ⟨313875000000,321500000000,769230769,920448718⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree077

namespace Borcea.ExteriorReplay.BoundedTree078
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨313875000000,317687500000,920448718,996057692⟩ :=
  ⟨34,by decide +kernel,Bounded078.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨313875000000,315781250000,996057692,1033862179⟩ :=
  ⟨33,by decide +kernel,Bounded078.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨313875000000,314828125000,1033862179,1071666667⟩ :=
  ⟨33,by decide +kernel,Bounded078.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨314828125000,315781250000,1033862179,1071666667⟩ :=
  ⟨34,by decide +kernel,Bounded078.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨315781250000,317687500000,996057692,1033862179⟩ :=
  ⟨34,by decide +kernel,Bounded078.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨315781250000,316734375000,1033862179,1071666667⟩ :=
  ⟨34,by decide +kernel,Bounded078.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨316734375000,317687500000,1033862179,1071666667⟩ :=
  ⟨34,by decide +kernel,Bounded078.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨313875000000,317687500000,920448718,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree078

namespace Borcea.ExteriorReplay.BoundedTree079
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨317687500000,321500000000,920448718,996057692⟩ :=
  ⟨34,by decide +kernel,Bounded079.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨317687500000,319593750000,996057692,1033862179⟩ :=
  ⟨34,by decide +kernel,Bounded079.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨317687500000,319593750000,1033862179,1071666667⟩ :=
  ⟨34,by decide +kernel,Bounded079.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨319593750000,321500000000,996057692,1033862179⟩ :=
  ⟨34,by decide +kernel,Bounded079.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨319593750000,321500000000,1033862179,1071666667⟩ :=
  ⟨34,by decide +kernel,Bounded079.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 36) (.leaf 38))) ((.splitY (.leaf 36) (.leaf 38))))))
def box : Box := ⟨317687500000,321500000000,920448718,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree079
