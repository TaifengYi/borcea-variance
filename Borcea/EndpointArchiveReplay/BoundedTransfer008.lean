import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded008
import Borcea.EndpointArchiveReplay.Bounded009
import Borcea.EndpointArchiveReplay.Bounded010
import Borcea.EndpointArchiveReplay.Bounded011
import Borcea.EndpointArchiveReplay.Bounded012
import Borcea.EndpointArchiveReplay.Bounded013
import Borcea.EndpointArchiveReplay.Bounded014
import Borcea.EndpointArchiveReplay.Bounded015

namespace Borcea.ExteriorReplay.BoundedTree008
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨271937500000,275750000000,769230769,869615384⟩ :=
  ⟨30,by decide +kernel,Bounded008.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 35) ⟨271937500000,273843750000,869615384,919807692⟩ :=
  ⟨30,by decide +kernel,Bounded008.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨271937500000,273843750000,919807692,970000000⟩ :=
  ⟨30,by decide +kernel,Bounded008.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨273843750000,275750000000,869615384,919807692⟩ :=
  ⟨30,by decide +kernel,Bounded008.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨273843750000,275750000000,919807692,970000000⟩ :=
  ⟨30,by decide +kernel,Bounded008.l4⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 35) (.leaf 37))) ((.splitY (.leaf 34) (.leaf 36))))))
def box : Box := ⟨271937500000,275750000000,769230769,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree008

namespace Borcea.ExteriorReplay.BoundedTree009
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨275750000000,279562500000,769230769,869615384⟩ :=
  ⟨30,by decide +kernel,Bounded009.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨275750000000,277656250000,869615384,919807692⟩ :=
  ⟨30,by decide +kernel,Bounded009.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨275750000000,277656250000,919807692,970000000⟩ :=
  ⟨30,by decide +kernel,Bounded009.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨277656250000,279562500000,869615384,919807692⟩ :=
  ⟨30,by decide +kernel,Bounded009.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨277656250000,279562500000,919807692,970000000⟩ :=
  ⟨30,by decide +kernel,Bounded009.l4⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 36))) ((.splitY (.leaf 34) (.leaf 36))))))
def box : Box := ⟨275750000000,279562500000,769230769,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree009

namespace Borcea.ExteriorReplay.BoundedTree010
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨279562500000,283375000000,769230769,869615384⟩ :=
  ⟨31,by decide +kernel,Bounded010.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨279562500000,281468750000,869615384,919807692⟩ :=
  ⟨31,by decide +kernel,Bounded010.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨279562500000,281468750000,919807692,970000000⟩ :=
  ⟨30,by decide +kernel,Bounded010.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨281468750000,283375000000,869615384,919807692⟩ :=
  ⟨31,by decide +kernel,Bounded010.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨281468750000,283375000000,919807692,970000000⟩ :=
  ⟨31,by decide +kernel,Bounded010.l4⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 36))) ((.splitY (.leaf 34) (.leaf 36))))))
def box : Box := ⟨279562500000,283375000000,769230769,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree010

namespace Borcea.ExteriorReplay.BoundedTree011
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨283375000000,287187500000,769230769,869615384⟩ :=
  ⟨31,by decide +kernel,Bounded011.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨283375000000,285281250000,869615384,970000000⟩ :=
  ⟨31,by decide +kernel,Bounded011.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨285281250000,287187500000,869615384,970000000⟩ :=
  ⟨31,by decide +kernel,Bounded011.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 34) ⟨287187500000,291000000000,769230769,869615384⟩ :=
  ⟨31,by decide +kernel,Bounded011.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨287187500000,289093750000,869615384,970000000⟩ :=
  ⟨31,by decide +kernel,Bounded011.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨289093750000,291000000000,869615384,970000000⟩ :=
  ⟨31,by decide +kernel,Bounded011.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 37) (.leaf 36))))) ((.splitY (.leaf 34) ((.splitK (.leaf 36) (.leaf 36))))))
def box : Box := ⟨283375000000,291000000000,769230769,970000000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree011

namespace Borcea.ExteriorReplay.BoundedTree012
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨291000000000,294812500000,769230769,920448718⟩ :=
  ⟨32,by decide +kernel,Bounded012.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨294812500000,298625000000,769230769,920448718⟩ :=
  ⟨32,by decide +kernel,Bounded012.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨291000000000,298625000000,769230769,920448718⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree012

namespace Borcea.ExteriorReplay.BoundedTree013
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,292906250000,920448718,996057692⟩ :=
  ⟨31,by decide +kernel,Bounded013.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292906250000,294812500000,920448718,996057692⟩ :=
  ⟨32,by decide +kernel,Bounded013.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,294812500000,920448718,996057692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree013

namespace Borcea.ExteriorReplay.BoundedTree014
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291953125000,996057692,1033862179⟩ :=
  ⟨31,by decide +kernel,Bounded014.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291953125000,292906250000,996057692,1033862179⟩ :=
  ⟨31,by decide +kernel,Bounded014.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,292906250000,996057692,1033862179⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree014

namespace Borcea.ExteriorReplay.BoundedTree015
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291476562500,1033862179,1052764423⟩ :=
  ⟨31,by decide +kernel,Bounded015.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291476562500,291953125000,1033862179,1052764423⟩ :=
  ⟨31,by decide +kernel,Bounded015.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,291953125000,1033862179,1052764423⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree015
