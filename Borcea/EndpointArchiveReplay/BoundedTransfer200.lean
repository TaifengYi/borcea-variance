import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded200
import Borcea.EndpointArchiveReplay.Bounded201
import Borcea.EndpointArchiveReplay.Bounded202
import Borcea.EndpointArchiveReplay.Bounded203
import Borcea.EndpointArchiveReplay.Bounded204
import Borcea.EndpointArchiveReplay.Bounded205
import Borcea.EndpointArchiveReplay.Bounded206
import Borcea.EndpointArchiveReplay.Bounded207

namespace Borcea.ExteriorReplay.BoundedTree200
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨487781250000,496359375000,1217948718,1330128205⟩ :=
  ⟨50,by decide +kernel,Bounded200.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨487781250000,496359375000,1330128205,1442307692⟩ :=
  ⟨49,by decide +kernel,Bounded200.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨496359375000,504937500000,1217948718,1330128205⟩ :=
  ⟨51,by decide +kernel,Bounded200.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨496359375000,504937500000,1330128205,1442307692⟩ :=
  ⟨50,by decide +kernel,Bounded200.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 34) (.leaf 38))) ((.splitY (.leaf 34) (.leaf 37))))
def box : Box := ⟨487781250000,504937500000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree200

namespace Borcea.ExteriorReplay.BoundedTree201
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨487781250000,492070312500,1442307692,1498397435⟩ :=
  ⟨49,by decide +kernel,Bounded201.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨487781250000,492070312500,1498397435,1554487179⟩ :=
  ⟨49,by decide +kernel,Bounded201.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨492070312500,496359375000,1442307692,1498397435⟩ :=
  ⟨50,by decide +kernel,Bounded201.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨492070312500,496359375000,1498397435,1554487179⟩ :=
  ⟨49,by decide +kernel,Bounded201.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 36) (.leaf 38))) ((.splitY (.leaf 36) (.leaf 38))))
def box : Box := ⟨487781250000,496359375000,1442307692,1554487179⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree201

namespace Borcea.ExteriorReplay.BoundedTree202
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨487781250000,489925781250,1554487179,1610576923⟩ :=
  ⟨48,by decide +kernel,Bounded202.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨489925781250,492070312500,1554487179,1610576923⟩ :=
  ⟨49,by decide +kernel,Bounded202.l1⟩

def tree : Tree := (.splitK (.leaf 39) (.leaf 39))
def box : Box := ⟨487781250000,492070312500,1554487179,1610576923⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree202

namespace Borcea.ExteriorReplay.BoundedTree203
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨487781250000,489925781250,1610576923,1638621795⟩ :=
  ⟨48,by decide +kernel,Bounded203.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨487781250000,488853515625,1638621795,1652644231⟩ :=
  ⟨48,by decide +kernel,Bounded203.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨487781250000,488853515625,1652644231,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded203.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨488853515625,489925781250,1638621795,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded203.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨489925781250,492070312500,1610576923,1638621795⟩ :=
  ⟨49,by decide +kernel,Bounded203.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨489925781250,490998046875,1638621795,1666666667⟩ :=
  ⟨48,by decide +kernel,Bounded203.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨490998046875,492070312500,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded203.l6⟩

def tree : Tree := (.splitK ((.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨487781250000,492070312500,1610576923,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree203

namespace Borcea.ExteriorReplay.BoundedTree204
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨492070312500,494214843750,1554487179,1610576923⟩ :=
  ⟨49,by decide +kernel,Bounded204.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨494214843750,496359375000,1554487179,1610576923⟩ :=
  ⟨49,by decide +kernel,Bounded204.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨492070312500,494214843750,1610576923,1638621795⟩ :=
  ⟨49,by decide +kernel,Bounded204.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨492070312500,493142578125,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded204.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨493142578125,494214843750,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded204.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨494214843750,496359375000,1610576923,1638621795⟩ :=
  ⟨49,by decide +kernel,Bounded204.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨494214843750,495287109375,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded204.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨495287109375,496359375000,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded204.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 39) (.leaf 39))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨492070312500,496359375000,1554487179,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree204

namespace Borcea.ExteriorReplay.BoundedTree205
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨496359375000,500648437500,1442307692,1498397435⟩ :=
  ⟨50,by decide +kernel,Bounded205.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨496359375000,500648437500,1498397435,1554487179⟩ :=
  ⟨50,by decide +kernel,Bounded205.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨500648437500,504937500000,1442307692,1554487179⟩ :=
  ⟨50,by decide +kernel,Bounded205.l2⟩

def tree : Tree := (.splitK ((.splitY (.leaf 36) (.leaf 38))) (.leaf 38))
def box : Box := ⟨496359375000,504937500000,1442307692,1554487179⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,l2⟩

end Borcea.ExteriorReplay.BoundedTree205

namespace Borcea.ExteriorReplay.BoundedTree206
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨496359375000,498503906250,1554487179,1610576923⟩ :=
  ⟨49,by decide +kernel,Bounded206.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨498503906250,500648437500,1554487179,1610576923⟩ :=
  ⟨50,by decide +kernel,Bounded206.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨496359375000,498503906250,1610576923,1638621795⟩ :=
  ⟨49,by decide +kernel,Bounded206.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨496359375000,497431640625,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded206.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨497431640625,498503906250,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded206.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨498503906250,500648437500,1610576923,1638621795⟩ :=
  ⟨49,by decide +kernel,Bounded206.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨498503906250,499576171875,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded206.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨499576171875,500648437500,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded206.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 38) (.leaf 38))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨496359375000,500648437500,1554487179,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree206

namespace Borcea.ExteriorReplay.BoundedTree207
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨500648437500,502792968750,1554487179,1610576923⟩ :=
  ⟨50,by decide +kernel,Bounded207.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨502792968750,504937500000,1554487179,1610576923⟩ :=
  ⟨50,by decide +kernel,Bounded207.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨500648437500,502792968750,1610576923,1638621795⟩ :=
  ⟨49,by decide +kernel,Bounded207.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨500648437500,502792968750,1638621795,1666666667⟩ :=
  ⟨49,by decide +kernel,Bounded207.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨502792968750,504937500000,1610576923,1638621795⟩ :=
  ⟨50,by decide +kernel,Bounded207.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨502792968750,504937500000,1638621795,1666666667⟩ :=
  ⟨50,by decide +kernel,Bounded207.l5⟩

def tree : Tree := (.splitY ((.splitK (.leaf 38) (.leaf 38))) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨500648437500,504937500000,1554487179,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree207
