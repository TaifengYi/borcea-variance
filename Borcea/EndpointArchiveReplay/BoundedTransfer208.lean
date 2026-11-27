import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded208
import Borcea.EndpointArchiveReplay.Bounded209
import Borcea.EndpointArchiveReplay.Bounded210
import Borcea.EndpointArchiveReplay.Bounded211
import Borcea.EndpointArchiveReplay.Bounded212
import Borcea.EndpointArchiveReplay.Bounded213
import Borcea.EndpointArchiveReplay.Bounded214
import Borcea.EndpointArchiveReplay.Bounded215

namespace Borcea.ExteriorReplay.BoundedTree208
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨504937500000,513515625000,1217948718,1330128205⟩ :=
  ⟨52,by decide +kernel,Bounded208.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨504937500000,513515625000,1330128205,1442307692⟩ :=
  ⟨51,by decide +kernel,Bounded208.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨513515625000,522093750000,1217948718,1330128205⟩ :=
  ⟨53,by decide +kernel,Bounded208.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨513515625000,522093750000,1330128205,1442307692⟩ :=
  ⟨52,by decide +kernel,Bounded208.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 34) (.leaf 37))) ((.splitY (.leaf 33) (.leaf 37))))
def box : Box := ⟨504937500000,522093750000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree208

namespace Borcea.ExteriorReplay.BoundedTree209
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨504937500000,509226562500,1442307692,1554487179⟩ :=
  ⟨50,by decide +kernel,Bounded209.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨509226562500,513515625000,1442307692,1554487179⟩ :=
  ⟨51,by decide +kernel,Bounded209.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨504937500000,513515625000,1442307692,1554487179⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree209

namespace Borcea.ExteriorReplay.BoundedTree210
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨504937500000,509226562500,1554487179,1610576923⟩ :=
  ⟨50,by decide +kernel,Bounded210.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨504937500000,507082031250,1610576923,1638621795⟩ :=
  ⟨50,by decide +kernel,Bounded210.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨504937500000,507082031250,1638621795,1666666667⟩ :=
  ⟨50,by decide +kernel,Bounded210.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨507082031250,509226562500,1610576923,1638621795⟩ :=
  ⟨50,by decide +kernel,Bounded210.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨507082031250,509226562500,1638621795,1666666667⟩ :=
  ⟨50,by decide +kernel,Bounded210.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨504937500000,509226562500,1554487179,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree210

namespace Borcea.ExteriorReplay.BoundedTree211
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨509226562500,513515625000,1554487179,1610576923⟩ :=
  ⟨50,by decide +kernel,Bounded211.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨509226562500,511371093750,1610576923,1638621795⟩ :=
  ⟨50,by decide +kernel,Bounded211.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨509226562500,511371093750,1638621795,1666666667⟩ :=
  ⟨50,by decide +kernel,Bounded211.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨511371093750,513515625000,1610576923,1638621795⟩ :=
  ⟨51,by decide +kernel,Bounded211.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨511371093750,513515625000,1638621795,1666666667⟩ :=
  ⟨50,by decide +kernel,Bounded211.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨509226562500,513515625000,1554487179,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree211

namespace Borcea.ExteriorReplay.BoundedTree212
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨513515625000,517804687500,1442307692,1554487179⟩ :=
  ⟨51,by decide +kernel,Bounded212.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨517804687500,522093750000,1442307692,1554487179⟩ :=
  ⟨52,by decide +kernel,Bounded212.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨513515625000,522093750000,1442307692,1554487179⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree212

namespace Borcea.ExteriorReplay.BoundedTree213
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨513515625000,517804687500,1554487179,1610576923⟩ :=
  ⟨51,by decide +kernel,Bounded213.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨513515625000,515660156250,1610576923,1638621795⟩ :=
  ⟨51,by decide +kernel,Bounded213.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨513515625000,515660156250,1638621795,1666666667⟩ :=
  ⟨51,by decide +kernel,Bounded213.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨515660156250,517804687500,1610576923,1666666667⟩ :=
  ⟨51,by decide +kernel,Bounded213.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨517804687500,522093750000,1554487179,1610576923⟩ :=
  ⟨51,by decide +kernel,Bounded213.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨517804687500,519949218750,1610576923,1666666667⟩ :=
  ⟨51,by decide +kernel,Bounded213.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨519949218750,522093750000,1610576923,1666666667⟩ :=
  ⟨51,by decide +kernel,Bounded213.l6⟩

def tree : Tree := (.splitK ((.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) (.leaf 40))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨513515625000,522093750000,1554487179,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree213

namespace Borcea.ExteriorReplay.BoundedTree214
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨522093750000,530671875000,1217948718,1330128205⟩ :=
  ⟨53,by decide +kernel,Bounded214.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨522093750000,530671875000,1330128205,1442307692⟩ :=
  ⟨53,by decide +kernel,Bounded214.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨530671875000,539250000000,1217948718,1330128205⟩ :=
  ⟨54,by decide +kernel,Bounded214.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨530671875000,539250000000,1330128205,1442307692⟩ :=
  ⟨53,by decide +kernel,Bounded214.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 33) (.leaf 36))) ((.splitY (.leaf 33) (.leaf 36))))
def box : Box := ⟨522093750000,539250000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree214

namespace Borcea.ExteriorReplay.BoundedTree215
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨522093750000,526382812500,1442307692,1554487179⟩ :=
  ⟨52,by decide +kernel,Bounded215.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨526382812500,530671875000,1442307692,1554487179⟩ :=
  ⟨52,by decide +kernel,Bounded215.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨522093750000,526382812500,1554487179,1610576923⟩ :=
  ⟨52,by decide +kernel,Bounded215.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨522093750000,524238281250,1610576923,1666666667⟩ :=
  ⟨51,by decide +kernel,Bounded215.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨524238281250,526382812500,1610576923,1666666667⟩ :=
  ⟨52,by decide +kernel,Bounded215.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨526382812500,530671875000,1554487179,1610576923⟩ :=
  ⟨52,by decide +kernel,Bounded215.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨526382812500,528527343750,1610576923,1666666667⟩ :=
  ⟨52,by decide +kernel,Bounded215.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨528527343750,530671875000,1610576923,1666666667⟩ :=
  ⟨52,by decide +kernel,Bounded215.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 38) (.leaf 38))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨522093750000,530671875000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree215
