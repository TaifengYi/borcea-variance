import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded192
import Borcea.EndpointArchiveReplay.Bounded193
import Borcea.EndpointArchiveReplay.Bounded194
import Borcea.EndpointArchiveReplay.Bounded195
import Borcea.EndpointArchiveReplay.Bounded196
import Borcea.EndpointArchiveReplay.Bounded197
import Borcea.EndpointArchiveReplay.Bounded198
import Borcea.EndpointArchiveReplay.Bounded199

namespace Borcea.ExteriorReplay.BoundedTree192
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨477058593750,478130859375,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded192.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨477058593750,477594726562,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded192.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨477058593750,477594726562,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded192.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨477594726562,478130859375,1652644231,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded192.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨478130859375,479203125000,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded192.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨478130859375,478666992187,1652644231,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded192.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨478666992187,479203125000,1652644231,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded192.l6⟩

def tree : Tree := (.splitK ((.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨477058593750,479203125000,1638621795,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree192

namespace Borcea.ExteriorReplay.BoundedTree193
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨479203125000,483492187500,1442307692,1498397435⟩ :=
  ⟨48,by decide +kernel,Bounded193.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨479203125000,483492187500,1498397435,1554487179⟩ :=
  ⟨48,by decide +kernel,Bounded193.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨483492187500,487781250000,1442307692,1498397435⟩ :=
  ⟨49,by decide +kernel,Bounded193.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨483492187500,487781250000,1498397435,1554487179⟩ :=
  ⟨48,by decide +kernel,Bounded193.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))
def box : Box := ⟨479203125000,487781250000,1442307692,1554487179⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree193

namespace Borcea.ExteriorReplay.BoundedTree194
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨479203125000,481347656250,1554487179,1582532051⟩ :=
  ⟨48,by decide +kernel,Bounded194.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨479203125000,481347656250,1582532051,1610576923⟩ :=
  ⟨48,by decide +kernel,Bounded194.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨481347656250,483492187500,1554487179,1610576923⟩ :=
  ⟨48,by decide +kernel,Bounded194.l2⟩

def tree : Tree := (.splitK ((.splitY (.leaf 38) (.leaf 39))) (.leaf 39))
def box : Box := ⟨479203125000,483492187500,1554487179,1610576923⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,l2⟩

end Borcea.ExteriorReplay.BoundedTree194

namespace Borcea.ExteriorReplay.BoundedTree195
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨479203125000,480275390625,1610576923,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded195.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨480275390625,481347656250,1610576923,1638621795⟩ :=
  ⟨48,by decide +kernel,Bounded195.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨479203125000,480275390625,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded195.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨479203125000,479739257812,1652644231,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded195.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨479739257812,480275390625,1652644231,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded195.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨480275390625,481347656250,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded195.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨480275390625,480811523437,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded195.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨480811523437,481347656250,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded195.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 39) (.leaf 39))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨479203125000,481347656250,1610576923,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree195

namespace Borcea.ExteriorReplay.BoundedTree196
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨481347656250,482419921875,1610576923,1638621795⟩ :=
  ⟨48,by decide +kernel,Bounded196.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨482419921875,483492187500,1610576923,1638621795⟩ :=
  ⟨48,by decide +kernel,Bounded196.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨481347656250,482419921875,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded196.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨481347656250,481883789062,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded196.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨481883789062,482419921875,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded196.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨482419921875,483492187500,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded196.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨482419921875,483492187500,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded196.l6⟩

def tree : Tree := (.splitY ((.splitK (.leaf 39) (.leaf 39))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨481347656250,483492187500,1610576923,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree196

namespace Borcea.ExteriorReplay.BoundedTree197
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨483492187500,485636718750,1554487179,1610576923⟩ :=
  ⟨48,by decide +kernel,Bounded197.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨485636718750,487781250000,1554487179,1610576923⟩ :=
  ⟨48,by decide +kernel,Bounded197.l1⟩

def tree : Tree := (.splitK (.leaf 39) (.leaf 39))
def box : Box := ⟨483492187500,487781250000,1554487179,1610576923⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree197

namespace Borcea.ExteriorReplay.BoundedTree198
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨483492187500,485636718750,1610576923,1638621795⟩ :=
  ⟨48,by decide +kernel,Bounded198.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨483492187500,484564453125,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded198.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨483492187500,484564453125,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded198.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨484564453125,485636718750,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded198.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨484564453125,485636718750,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded198.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨483492187500,485636718750,1610576923,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree198

namespace Borcea.ExteriorReplay.BoundedTree199
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨485636718750,487781250000,1610576923,1638621795⟩ :=
  ⟨48,by decide +kernel,Bounded199.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨485636718750,486708984375,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded199.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨485636718750,486708984375,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded199.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨486708984375,487781250000,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded199.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨486708984375,487781250000,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded199.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨485636718750,487781250000,1610576923,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree199
