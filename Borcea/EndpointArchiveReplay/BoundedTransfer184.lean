import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded184
import Borcea.EndpointArchiveReplay.Bounded185
import Borcea.EndpointArchiveReplay.Bounded186
import Borcea.EndpointArchiveReplay.Bounded187
import Borcea.EndpointArchiveReplay.Bounded188
import Borcea.EndpointArchiveReplay.Bounded189
import Borcea.EndpointArchiveReplay.Bounded190
import Borcea.EndpointArchiveReplay.Bounded191

namespace Borcea.ExteriorReplay.BoundedTree184
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472769531250,473841796875,1610576923,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded184.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473841796875,474914062500,1610576923,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded184.l1⟩

def tree : Tree := (.splitK (.leaf 39) (.leaf 39))
def box : Box := ⟨472769531250,474914062500,1610576923,1638621795⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree184

namespace Borcea.ExteriorReplay.BoundedTree185
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472769531250,473305664062,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded185.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473305664062,473841796875,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded185.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472769531250,473305664062,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded185.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472769531250,473037597656,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded185.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473037597656,473305664062,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded185.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473305664062,473841796875,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded185.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473305664062,473573730468,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded185.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473573730468,473841796875,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded185.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 39) (.leaf 39))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨472769531250,473841796875,1638621795,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree185

namespace Borcea.ExteriorReplay.BoundedTree186
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473841796875,474377929687,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded186.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474377929687,474914062500,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded186.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473841796875,474377929687,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded186.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨473841796875,474109863281,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded186.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474109863281,474377929687,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded186.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474377929687,474914062500,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded186.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474377929687,474914062500,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded186.l6⟩

def tree : Tree := (.splitY ((.splitK (.leaf 39) (.leaf 39))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨473841796875,474914062500,1638621795,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree186

namespace Borcea.ExteriorReplay.BoundedTree187
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨474914062500,477058593750,1554487179,1582532051⟩ :=
  ⟨47,by decide +kernel,Bounded187.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474914062500,477058593750,1582532051,1610576923⟩ :=
  ⟨47,by decide +kernel,Bounded187.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨477058593750,479203125000,1554487179,1582532051⟩ :=
  ⟨48,by decide +kernel,Bounded187.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨477058593750,479203125000,1582532051,1610576923⟩ :=
  ⟨47,by decide +kernel,Bounded187.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))
def box : Box := ⟨474914062500,479203125000,1554487179,1610576923⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree187

namespace Borcea.ExteriorReplay.BoundedTree188
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474914062500,475986328125,1610576923,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded188.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨475986328125,477058593750,1610576923,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded188.l1⟩

def tree : Tree := (.splitK (.leaf 39) (.leaf 39))
def box : Box := ⟨474914062500,477058593750,1610576923,1638621795⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree188

namespace Borcea.ExteriorReplay.BoundedTree189
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474914062500,475986328125,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded189.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474914062500,475450195312,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded189.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨474914062500,475450195312,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded189.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨475450195312,475986328125,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded189.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨475450195312,475986328125,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded189.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨474914062500,475986328125,1638621795,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree189

namespace Borcea.ExteriorReplay.BoundedTree190
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨475986328125,477058593750,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded190.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨475986328125,476522460937,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded190.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨475986328125,476522460937,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded190.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨476522460937,477058593750,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded190.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨476522460937,477058593750,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded190.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨475986328125,477058593750,1638621795,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree190

namespace Borcea.ExteriorReplay.BoundedTree191
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨477058593750,478130859375,1610576923,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded191.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨478130859375,479203125000,1610576923,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded191.l1⟩

def tree : Tree := (.splitK (.leaf 39) (.leaf 39))
def box : Box := ⟨477058593750,479203125000,1610576923,1638621795⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree191
