import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded216
import Borcea.EndpointArchiveReplay.Bounded217
import Borcea.EndpointArchiveReplay.Bounded218
import Borcea.EndpointArchiveReplay.Bounded219
import Borcea.EndpointArchiveReplay.Bounded220
import Borcea.EndpointArchiveReplay.Bounded221
import Borcea.EndpointArchiveReplay.Bounded222
import Borcea.EndpointArchiveReplay.Bounded223

namespace Borcea.ExteriorReplay.BoundedTree216
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨530671875000,534960937500,1442307692,1554487179⟩ :=
  ⟨53,by decide +kernel,Bounded216.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨534960937500,539250000000,1442307692,1554487179⟩ :=
  ⟨53,by decide +kernel,Bounded216.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨530671875000,534960937500,1554487179,1610576923⟩ :=
  ⟨53,by decide +kernel,Bounded216.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨530671875000,532816406250,1610576923,1666666667⟩ :=
  ⟨52,by decide +kernel,Bounded216.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨532816406250,534960937500,1610576923,1666666667⟩ :=
  ⟨52,by decide +kernel,Bounded216.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨534960937500,539250000000,1554487179,1610576923⟩ :=
  ⟨53,by decide +kernel,Bounded216.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨534960937500,537105468750,1610576923,1666666667⟩ :=
  ⟨53,by decide +kernel,Bounded216.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨537105468750,539250000000,1610576923,1666666667⟩ :=
  ⟨53,by decide +kernel,Bounded216.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 38) (.leaf 38))) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨530671875000,539250000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree216

namespace Borcea.ExteriorReplay.BoundedTree217
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 28) ⟨539250000000,556406250000,769230769,993589743⟩ :=
  ⟨57,by decide +kernel,Bounded217.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨539250000000,556406250000,993589743,1217948718⟩ :=
  ⟨56,by decide +kernel,Bounded217.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 27) ⟨556406250000,573562500000,769230769,993589743⟩ :=
  ⟨59,by decide +kernel,Bounded217.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨556406250000,573562500000,993589743,1217948718⟩ :=
  ⟨57,by decide +kernel,Bounded217.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 27) ⟨573562500000,590718750000,769230769,993589743⟩ :=
  ⟨60,by decide +kernel,Bounded217.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨573562500000,590718750000,993589743,1217948718⟩ :=
  ⟨59,by decide +kernel,Bounded217.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 26) ⟨590718750000,607875000000,769230769,993589743⟩ :=
  ⟨62,by decide +kernel,Bounded217.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨590718750000,607875000000,993589743,1217948718⟩ :=
  ⟨60,by decide +kernel,Bounded217.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 28) (.leaf 35))) ((.splitY (.leaf 27) (.leaf 35))))) ((.splitK ((.splitY (.leaf 27) (.leaf 34))) ((.splitY (.leaf 26) (.leaf 34))))))
def box : Box := ⟨539250000000,607875000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree217

namespace Borcea.ExteriorReplay.BoundedTree218
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 26) ⟨607875000000,625031250000,769230769,993589743⟩ :=
  ⟨64,by decide +kernel,Bounded218.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨607875000000,625031250000,993589743,1217948718⟩ :=
  ⟨62,by decide +kernel,Bounded218.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 26) ⟨625031250000,642187500000,769230769,993589743⟩ :=
  ⟨65,by decide +kernel,Bounded218.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨625031250000,642187500000,993589743,1217948718⟩ :=
  ⟨64,by decide +kernel,Bounded218.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨642187500000,659343750000,769230769,993589743⟩ :=
  ⟨67,by decide +kernel,Bounded218.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨642187500000,659343750000,993589743,1217948718⟩ :=
  ⟨66,by decide +kernel,Bounded218.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨659343750000,676500000000,769230769,993589743⟩ :=
  ⟨69,by decide +kernel,Bounded218.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨659343750000,676500000000,993589743,1217948718⟩ :=
  ⟨67,by decide +kernel,Bounded218.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 26) (.leaf 33))) ((.splitY (.leaf 26) (.leaf 33))))) ((.splitK ((.splitY (.leaf 25) (.leaf 32))) ((.splitY (.leaf 25) (.leaf 32))))))
def box : Box := ⟨607875000000,676500000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree218

namespace Borcea.ExteriorReplay.BoundedTree219
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨539250000000,547828125000,1217948718,1330128205⟩ :=
  ⟨55,by decide +kernel,Bounded219.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨539250000000,547828125000,1330128205,1442307692⟩ :=
  ⟨54,by decide +kernel,Bounded219.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨547828125000,556406250000,1217948718,1330128205⟩ :=
  ⟨56,by decide +kernel,Bounded219.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨547828125000,556406250000,1330128205,1442307692⟩ :=
  ⟨55,by decide +kernel,Bounded219.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨556406250000,564984375000,1217948718,1442307692⟩ :=
  ⟨56,by decide +kernel,Bounded219.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨564984375000,573562500000,1217948718,1442307692⟩ :=
  ⟨57,by decide +kernel,Bounded219.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 33) (.leaf 36))) ((.splitY (.leaf 33) (.leaf 36))))) ((.splitK (.leaf 37) (.leaf 37))))
def box : Box := ⟨539250000000,573562500000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree219

namespace Borcea.ExteriorReplay.BoundedTree220
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨573562500000,582140625000,1217948718,1442307692⟩ :=
  ⟨58,by decide +kernel,Bounded220.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨582140625000,590718750000,1217948718,1442307692⟩ :=
  ⟨58,by decide +kernel,Bounded220.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨590718750000,599296875000,1217948718,1442307692⟩ :=
  ⟨59,by decide +kernel,Bounded220.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨599296875000,607875000000,1217948718,1442307692⟩ :=
  ⟨60,by decide +kernel,Bounded220.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 37) (.leaf 37))) ((.splitK (.leaf 37) (.leaf 36))))
def box : Box := ⟨573562500000,607875000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree220

namespace Borcea.ExteriorReplay.BoundedTree221
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨607875000000,616453125000,1217948718,1442307692⟩ :=
  ⟨61,by decide +kernel,Bounded221.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨616453125000,625031250000,1217948718,1442307692⟩ :=
  ⟨62,by decide +kernel,Bounded221.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨625031250000,633609375000,1217948718,1442307692⟩ :=
  ⟨62,by decide +kernel,Bounded221.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨633609375000,642187500000,1217948718,1442307692⟩ :=
  ⟨63,by decide +kernel,Bounded221.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨642187500000,650765625000,1217948718,1442307692⟩ :=
  ⟨64,by decide +kernel,Bounded221.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨650765625000,659343750000,1217948718,1442307692⟩ :=
  ⟨65,by decide +kernel,Bounded221.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨659343750000,667921875000,1217948718,1442307692⟩ :=
  ⟨66,by decide +kernel,Bounded221.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨667921875000,676500000000,1217948718,1442307692⟩ :=
  ⟨67,by decide +kernel,Bounded221.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 36) (.leaf 36))) ((.splitK (.leaf 36) (.leaf 36))))) ((.splitK ((.splitK (.leaf 36) (.leaf 35))) ((.splitK (.leaf 35) (.leaf 35))))))
def box : Box := ⟨607875000000,676500000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree221

namespace Borcea.ExteriorReplay.BoundedTree222
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨539250000000,543539062500,1442307692,1554487179⟩ :=
  ⟨54,by decide +kernel,Bounded222.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨543539062500,547828125000,1442307692,1554487179⟩ :=
  ⟨54,by decide +kernel,Bounded222.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨539250000000,543539062500,1554487179,1610576923⟩ :=
  ⟨53,by decide +kernel,Bounded222.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨539250000000,543539062500,1610576923,1666666667⟩ :=
  ⟨53,by decide +kernel,Bounded222.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨543539062500,547828125000,1554487179,1610576923⟩ :=
  ⟨54,by decide +kernel,Bounded222.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨543539062500,547828125000,1610576923,1666666667⟩ :=
  ⟨54,by decide +kernel,Bounded222.l5⟩

def tree : Tree := (.splitY ((.splitK (.leaf 37) (.leaf 37))) ((.splitK ((.splitY (.leaf 38) (.leaf 40))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨539250000000,547828125000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree222

namespace Borcea.ExteriorReplay.BoundedTree223
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨547828125000,556406250000,1442307692,1554487179⟩ :=
  ⟨54,by decide +kernel,Bounded223.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨547828125000,552117187500,1554487179,1610576923⟩ :=
  ⟨54,by decide +kernel,Bounded223.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨547828125000,552117187500,1610576923,1666666667⟩ :=
  ⟨54,by decide +kernel,Bounded223.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨552117187500,556406250000,1554487179,1610576923⟩ :=
  ⟨54,by decide +kernel,Bounded223.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨552117187500,556406250000,1610576923,1666666667⟩ :=
  ⟨54,by decide +kernel,Bounded223.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨547828125000,556406250000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree223
