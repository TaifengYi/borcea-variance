import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded224
import Borcea.EndpointArchiveReplay.Bounded225
import Borcea.EndpointArchiveReplay.Bounded226
import Borcea.EndpointArchiveReplay.Bounded227
import Borcea.EndpointArchiveReplay.Bounded228
import Borcea.EndpointArchiveReplay.Bounded229
import Borcea.EndpointArchiveReplay.Bounded230
import Borcea.EndpointArchiveReplay.Bounded231

namespace Borcea.ExteriorReplay.BoundedTree224
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨556406250000,564984375000,1442307692,1554487179⟩ :=
  ⟨55,by decide +kernel,Bounded224.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨556406250000,560695312500,1554487179,1610576923⟩ :=
  ⟨55,by decide +kernel,Bounded224.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨556406250000,560695312500,1610576923,1666666667⟩ :=
  ⟨55,by decide +kernel,Bounded224.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨560695312500,564984375000,1554487179,1610576923⟩ :=
  ⟨55,by decide +kernel,Bounded224.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨560695312500,564984375000,1610576923,1666666667⟩ :=
  ⟨55,by decide +kernel,Bounded224.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨556406250000,564984375000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree224

namespace Borcea.ExteriorReplay.BoundedTree225
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨564984375000,573562500000,1442307692,1554487179⟩ :=
  ⟨56,by decide +kernel,Bounded225.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨564984375000,569273437500,1554487179,1610576923⟩ :=
  ⟨56,by decide +kernel,Bounded225.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨564984375000,569273437500,1610576923,1666666667⟩ :=
  ⟨55,by decide +kernel,Bounded225.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨569273437500,573562500000,1554487179,1666666667⟩ :=
  ⟨56,by decide +kernel,Bounded225.l3⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) (.leaf 40))))
def box : Box := ⟨564984375000,573562500000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree225

namespace Borcea.ExteriorReplay.BoundedTree226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨573562500000,582140625000,1442307692,1554487179⟩ :=
  ⟨57,by decide +kernel,Bounded226.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨573562500000,577851562500,1554487179,1666666667⟩ :=
  ⟨56,by decide +kernel,Bounded226.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨577851562500,582140625000,1554487179,1666666667⟩ :=
  ⟨56,by decide +kernel,Bounded226.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨582140625000,590718750000,1442307692,1554487179⟩ :=
  ⟨58,by decide +kernel,Bounded226.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨582140625000,586429687500,1554487179,1666666667⟩ :=
  ⟨57,by decide +kernel,Bounded226.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨586429687500,590718750000,1554487179,1666666667⟩ :=
  ⟨57,by decide +kernel,Bounded226.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 40) (.leaf 40))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨573562500000,590718750000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree226

namespace Borcea.ExteriorReplay.BoundedTree227
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨590718750000,599296875000,1442307692,1554487179⟩ :=
  ⟨58,by decide +kernel,Bounded227.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨590718750000,595007812500,1554487179,1666666667⟩ :=
  ⟨58,by decide +kernel,Bounded227.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨595007812500,599296875000,1554487179,1666666667⟩ :=
  ⟨58,by decide +kernel,Bounded227.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨599296875000,607875000000,1442307692,1554487179⟩ :=
  ⟨59,by decide +kernel,Bounded227.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨599296875000,603585937500,1554487179,1666666667⟩ :=
  ⟨59,by decide +kernel,Bounded227.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨603585937500,607875000000,1554487179,1666666667⟩ :=
  ⟨59,by decide +kernel,Bounded227.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨590718750000,607875000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree227

namespace Borcea.ExteriorReplay.BoundedTree228
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨607875000000,616453125000,1442307692,1554487179⟩ :=
  ⟨60,by decide +kernel,Bounded228.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨607875000000,612164062500,1554487179,1666666667⟩ :=
  ⟨59,by decide +kernel,Bounded228.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨612164062500,616453125000,1554487179,1666666667⟩ :=
  ⟨60,by decide +kernel,Bounded228.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨616453125000,625031250000,1442307692,1554487179⟩ :=
  ⟨61,by decide +kernel,Bounded228.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨616453125000,620742187500,1554487179,1666666667⟩ :=
  ⟨60,by decide +kernel,Bounded228.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨620742187500,625031250000,1554487179,1666666667⟩ :=
  ⟨60,by decide +kernel,Bounded228.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 37) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨607875000000,625031250000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree228

namespace Borcea.ExteriorReplay.BoundedTree229
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨625031250000,633609375000,1442307692,1554487179⟩ :=
  ⟨62,by decide +kernel,Bounded229.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨625031250000,633609375000,1554487179,1666666667⟩ :=
  ⟨61,by decide +kernel,Bounded229.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨633609375000,642187500000,1442307692,1554487179⟩ :=
  ⟨62,by decide +kernel,Bounded229.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨633609375000,642187500000,1554487179,1666666667⟩ :=
  ⟨62,by decide +kernel,Bounded229.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) (.leaf 40))) ((.splitY (.leaf 37) (.leaf 40))))
def box : Box := ⟨625031250000,642187500000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree229

namespace Borcea.ExteriorReplay.BoundedTree230
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨642187500000,650765625000,1442307692,1554487179⟩ :=
  ⟨63,by decide +kernel,Bounded230.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨642187500000,650765625000,1554487179,1666666667⟩ :=
  ⟨62,by decide +kernel,Bounded230.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨650765625000,659343750000,1442307692,1554487179⟩ :=
  ⟨64,by decide +kernel,Bounded230.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨650765625000,659343750000,1554487179,1666666667⟩ :=
  ⟨63,by decide +kernel,Bounded230.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨659343750000,667921875000,1442307692,1554487179⟩ :=
  ⟨65,by decide +kernel,Bounded230.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨659343750000,667921875000,1554487179,1666666667⟩ :=
  ⟨64,by decide +kernel,Bounded230.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨667921875000,676500000000,1442307692,1554487179⟩ :=
  ⟨66,by decide +kernel,Bounded230.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨667921875000,676500000000,1554487179,1666666667⟩ :=
  ⟨65,by decide +kernel,Bounded230.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 37) (.leaf 40))) ((.splitY (.leaf 36) (.leaf 39))))) ((.splitK ((.splitY (.leaf 36) (.leaf 39))) ((.splitY (.leaf 36) (.leaf 39))))))
def box : Box := ⟨642187500000,676500000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree230

namespace Borcea.ExteriorReplay.BoundedTree231
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨676500000000,693656250000,769230769,993589743⟩ :=
  ⟨71,by decide +kernel,Bounded231.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨676500000000,693656250000,993589743,1217948718⟩ :=
  ⟨69,by decide +kernel,Bounded231.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 24) ⟨693656250000,710812500000,769230769,993589743⟩ :=
  ⟨73,by decide +kernel,Bounded231.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 31) ⟨693656250000,710812500000,993589743,1217948718⟩ :=
  ⟨71,by decide +kernel,Bounded231.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 24) ⟨710812500000,727968750000,769230769,993589743⟩ :=
  ⟨74,by decide +kernel,Bounded231.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 31) ⟨710812500000,727968750000,993589743,1217948718⟩ :=
  ⟨72,by decide +kernel,Bounded231.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 24) ⟨727968750000,745125000000,769230769,993589743⟩ :=
  ⟨76,by decide +kernel,Bounded231.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 31) ⟨727968750000,745125000000,993589743,1217948718⟩ :=
  ⟨74,by decide +kernel,Bounded231.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 25) (.leaf 32))) ((.splitY (.leaf 24) (.leaf 31))))) ((.splitK ((.splitY (.leaf 24) (.leaf 31))) ((.splitY (.leaf 24) (.leaf 31))))))
def box : Box := ⟨676500000000,745125000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree231
