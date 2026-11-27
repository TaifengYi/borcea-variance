import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded232
import Borcea.EndpointArchiveReplay.Bounded233
import Borcea.EndpointArchiveReplay.Bounded234
import Borcea.EndpointArchiveReplay.Bounded235
import Borcea.EndpointArchiveReplay.Bounded236
import Borcea.EndpointArchiveReplay.Bounded237
import Borcea.EndpointArchiveReplay.Bounded238
import Borcea.EndpointArchiveReplay.Bounded239

namespace Borcea.ExteriorReplay.BoundedTree232
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 24) ⟨745125000000,762281250000,769230769,993589743⟩ :=
  ⟨77,by decide +kernel,Bounded232.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 30) ⟨745125000000,762281250000,993589743,1217948718⟩ :=
  ⟨76,by decide +kernel,Bounded232.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 23) ⟨762281250000,779437500000,769230769,993589743⟩ :=
  ⟨79,by decide +kernel,Bounded232.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 30) ⟨762281250000,779437500000,993589743,1217948718⟩ :=
  ⟨77,by decide +kernel,Bounded232.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 29) ⟨779437500000,813750000000,769230769,993589743⟩ :=
  ⟨81,by decide +kernel,Bounded232.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨779437500000,813750000000,993589743,1217948718⟩ :=
  ⟨79,by decide +kernel,Bounded232.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 24) (.leaf 30))) ((.splitY (.leaf 23) (.leaf 30))))) ((.splitY (.leaf 29) (.leaf 37))))
def box : Box := ⟨745125000000,813750000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree232

namespace Borcea.ExteriorReplay.BoundedTree233
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 28) ⟨813750000000,848062500000,769230769,993589743⟩ :=
  ⟨84,by decide +kernel,Bounded233.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨813750000000,848062500000,993589743,1217948718⟩ :=
  ⟨82,by decide +kernel,Bounded233.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 27) ⟨848062500000,882375000000,769230769,993589743⟩ :=
  ⟨87,by decide +kernel,Bounded233.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨848062500000,882375000000,993589743,1217948718⟩ :=
  ⟨85,by decide +kernel,Bounded233.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 27) ⟨882375000000,916687500000,769230769,993589743⟩ :=
  ⟨91,by decide +kernel,Bounded233.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨882375000000,916687500000,993589743,1217948718⟩ :=
  ⟨89,by decide +kernel,Bounded233.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 26) ⟨916687500000,951000000000,769230769,993589743⟩ :=
  ⟨94,by decide +kernel,Bounded233.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨916687500000,951000000000,993589743,1217948718⟩ :=
  ⟨92,by decide +kernel,Bounded233.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 28) (.leaf 36))) ((.splitY (.leaf 27) (.leaf 35))))) ((.splitK ((.splitY (.leaf 27) (.leaf 34))) ((.splitY (.leaf 26) (.leaf 34))))))
def box : Box := ⟨813750000000,951000000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree233

namespace Borcea.ExteriorReplay.BoundedTree234
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨676500000000,685078125000,1217948718,1442307692⟩ :=
  ⟨67,by decide +kernel,Bounded234.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨685078125000,693656250000,1217948718,1442307692⟩ :=
  ⟨68,by decide +kernel,Bounded234.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨693656250000,710812500000,1217948718,1442307692⟩ :=
  ⟨69,by decide +kernel,Bounded234.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨710812500000,727968750000,1217948718,1442307692⟩ :=
  ⟨71,by decide +kernel,Bounded234.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨727968750000,745125000000,1217948718,1442307692⟩ :=
  ⟨72,by decide +kernel,Bounded234.l4⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 35) (.leaf 35))) (.leaf 38))) ((.splitK (.leaf 37) (.leaf 37))))
def box : Box := ⟨676500000000,745125000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,l2⟩,⟨l3,l4⟩⟩

end Borcea.ExteriorReplay.BoundedTree234

namespace Borcea.ExteriorReplay.BoundedTree235
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨745125000000,762281250000,1217948718,1442307692⟩ :=
  ⟨74,by decide +kernel,Bounded235.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨762281250000,779437500000,1217948718,1442307692⟩ :=
  ⟨75,by decide +kernel,Bounded235.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨779437500000,796593750000,1217948718,1442307692⟩ :=
  ⟨77,by decide +kernel,Bounded235.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨796593750000,813750000000,1217948718,1442307692⟩ :=
  ⟨79,by decide +kernel,Bounded235.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 37) (.leaf 36))) ((.splitK (.leaf 36) (.leaf 36))))
def box : Box := ⟨745125000000,813750000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree235

namespace Borcea.ExteriorReplay.BoundedTree236
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨813750000000,830906250000,1217948718,1442307692⟩ :=
  ⟨80,by decide +kernel,Bounded236.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨830906250000,848062500000,1217948718,1442307692⟩ :=
  ⟨82,by decide +kernel,Bounded236.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨848062500000,865218750000,1217948718,1442307692⟩ :=
  ⟨83,by decide +kernel,Bounded236.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨865218750000,882375000000,1217948718,1442307692⟩ :=
  ⟨85,by decide +kernel,Bounded236.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨882375000000,899531250000,1217948718,1442307692⟩ :=
  ⟨87,by decide +kernel,Bounded236.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨899531250000,916687500000,1217948718,1442307692⟩ :=
  ⟨88,by decide +kernel,Bounded236.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨916687500000,933843750000,1217948718,1442307692⟩ :=
  ⟨90,by decide +kernel,Bounded236.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨933843750000,951000000000,1217948718,1442307692⟩ :=
  ⟨91,by decide +kernel,Bounded236.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 35) (.leaf 35))) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitK ((.splitK (.leaf 34) (.leaf 34))) ((.splitK (.leaf 34) (.leaf 34))))))
def box : Box := ⟨813750000000,951000000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree236

namespace Borcea.ExteriorReplay.BoundedTree237
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨676500000000,685078125000,1442307692,1554487179⟩ :=
  ⟨66,by decide +kernel,Bounded237.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨676500000000,685078125000,1554487179,1666666667⟩ :=
  ⟨66,by decide +kernel,Bounded237.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨685078125000,693656250000,1442307692,1554487179⟩ :=
  ⟨67,by decide +kernel,Bounded237.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨685078125000,693656250000,1554487179,1666666667⟩ :=
  ⟨66,by decide +kernel,Bounded237.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨693656250000,702234375000,1442307692,1554487179⟩ :=
  ⟨68,by decide +kernel,Bounded237.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨693656250000,702234375000,1554487179,1666666667⟩ :=
  ⟨67,by decide +kernel,Bounded237.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨702234375000,710812500000,1442307692,1554487179⟩ :=
  ⟨69,by decide +kernel,Bounded237.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨702234375000,710812500000,1554487179,1666666667⟩ :=
  ⟨68,by decide +kernel,Bounded237.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 36) (.leaf 39))) ((.splitY (.leaf 36) (.leaf 39))))) ((.splitK ((.splitY (.leaf 36) (.leaf 38))) ((.splitY (.leaf 35) (.leaf 38))))))
def box : Box := ⟨676500000000,710812500000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree237

namespace Borcea.ExteriorReplay.BoundedTree238
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨710812500000,719390625000,1442307692,1554487179⟩ :=
  ⟨70,by decide +kernel,Bounded238.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨710812500000,719390625000,1554487179,1666666667⟩ :=
  ⟨69,by decide +kernel,Bounded238.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨719390625000,727968750000,1442307692,1554487179⟩ :=
  ⟨70,by decide +kernel,Bounded238.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨719390625000,727968750000,1554487179,1666666667⟩ :=
  ⟨70,by decide +kernel,Bounded238.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨727968750000,736546875000,1442307692,1666666667⟩ :=
  ⟨71,by decide +kernel,Bounded238.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨736546875000,745125000000,1442307692,1666666667⟩ :=
  ⟨71,by decide +kernel,Bounded238.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 35) (.leaf 38))) ((.splitY (.leaf 35) (.leaf 38))))) ((.splitK (.leaf 40) (.leaf 40))))
def box : Box := ⟨710812500000,745125000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree238

namespace Borcea.ExteriorReplay.BoundedTree239
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨745125000000,753703125000,1442307692,1666666667⟩ :=
  ⟨72,by decide +kernel,Bounded239.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨753703125000,762281250000,1442307692,1666666667⟩ :=
  ⟨73,by decide +kernel,Bounded239.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨762281250000,770859375000,1442307692,1666666667⟩ :=
  ⟨74,by decide +kernel,Bounded239.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨770859375000,779437500000,1442307692,1666666667⟩ :=
  ⟨75,by decide +kernel,Bounded239.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨779437500000,788015625000,1442307692,1666666667⟩ :=
  ⟨75,by decide +kernel,Bounded239.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨788015625000,796593750000,1442307692,1666666667⟩ :=
  ⟨76,by decide +kernel,Bounded239.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨796593750000,805171875000,1442307692,1666666667⟩ :=
  ⟨77,by decide +kernel,Bounded239.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨805171875000,813750000000,1442307692,1666666667⟩ :=
  ⟨78,by decide +kernel,Bounded239.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 40) (.leaf 39))) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitK ((.splitK (.leaf 39) (.leaf 39))) ((.splitK (.leaf 39) (.leaf 39))))))
def box : Box := ⟨745125000000,813750000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree239
