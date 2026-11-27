import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded264
import Borcea.EndpointArchiveReplay.Bounded265
import Borcea.EndpointArchiveReplay.Bounded266
import Borcea.EndpointArchiveReplay.Bounded267
import Borcea.EndpointArchiveReplay.Bounded268
import Borcea.EndpointArchiveReplay.Bounded269
import Borcea.EndpointArchiveReplay.Bounded270
import Borcea.EndpointArchiveReplay.Bounded271

namespace Borcea.ExteriorReplay.BoundedTree264
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1751250000000,1782656250000,1217948718,1442307692⟩ :=
  ⟨167,by decide +kernel,Bounded264.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1782656250000,1814062500000,1217948718,1442307692⟩ :=
  ⟨170,by decide +kernel,Bounded264.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1814062500000,1845468750000,1217948718,1442307692⟩ :=
  ⟨172,by decide +kernel,Bounded264.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1845468750000,1876875000000,1217948718,1442307692⟩ :=
  ⟨176,by decide +kernel,Bounded264.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1876875000000,1908281250000,1217948718,1442307692⟩ :=
  ⟨178,by decide +kernel,Bounded264.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1908281250000,1939687500000,1217948718,1442307692⟩ :=
  ⟨181,by decide +kernel,Bounded264.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1939687500000,1971093750000,1217948718,1442307692⟩ :=
  ⟨184,by decide +kernel,Bounded264.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1971093750000,2002500000000,1217948718,1442307692⟩ :=
  ⟨187,by decide +kernel,Bounded264.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 32) (.leaf 32))) ((.splitK (.leaf 32) (.leaf 31))))) ((.splitK ((.splitK (.leaf 31) (.leaf 31))) ((.splitK (.leaf 31) (.leaf 31))))))
def box : Box := ⟨1751250000000,2002500000000,1217948718,1442307692⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree264

namespace Borcea.ExteriorReplay.BoundedTree265
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2002500000000,2065312500000,1217948718,1330128205⟩ :=
  ⟨192,by decide +kernel,Bounded265.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨2065312500000,2128125000000,1217948718,1330128205⟩ :=
  ⟨198,by decide +kernel,Bounded265.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨2128125000000,2190937500000,1217948718,1330128205⟩ :=
  ⟨204,by decide +kernel,Bounded265.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 28) ⟨2190937500000,2253750000000,1217948718,1330128205⟩ :=
  ⟨210,by decide +kernel,Bounded265.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 28) ⟨2253750000000,2316562500000,1217948718,1330128205⟩ :=
  ⟨215,by decide +kernel,Bounded265.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨2316562500000,2379375000000,1217948718,1330128205⟩ :=
  ⟨221,by decide +kernel,Bounded265.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨2379375000000,2442187500000,1217948718,1330128205⟩ :=
  ⟨227,by decide +kernel,Bounded265.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨2442187500000,2505000000000,1217948718,1330128205⟩ :=
  ⟨233,by decide +kernel,Bounded265.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 30) (.leaf 29))) ((.splitK (.leaf 29) (.leaf 28))))) ((.splitK ((.splitK (.leaf 28) (.leaf 27))) ((.splitK (.leaf 27) (.leaf 27))))))
def box : Box := ⟨2002500000000,2505000000000,1217948718,1330128205⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree265

namespace Borcea.ExteriorReplay.BoundedTree266
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2002500000000,2065312500000,1330128205,1442307692⟩ :=
  ⟨190,by decide +kernel,Bounded266.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2065312500000,2128125000000,1330128205,1442307692⟩ :=
  ⟨196,by decide +kernel,Bounded266.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2128125000000,2190937500000,1330128205,1442307692⟩ :=
  ⟨201,by decide +kernel,Bounded266.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2190937500000,2253750000000,1330128205,1442307692⟩ :=
  ⟨207,by decide +kernel,Bounded266.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2253750000000,2316562500000,1330128205,1442307692⟩ :=
  ⟨213,by decide +kernel,Bounded266.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2316562500000,2379375000000,1330128205,1442307692⟩ :=
  ⟨219,by decide +kernel,Bounded266.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2379375000000,2442187500000,1330128205,1442307692⟩ :=
  ⟨224,by decide +kernel,Bounded266.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2442187500000,2505000000000,1330128205,1442307692⟩ :=
  ⟨230,by decide +kernel,Bounded266.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 33) (.leaf 32))) ((.splitK (.leaf 32) (.leaf 32))))) ((.splitK ((.splitK (.leaf 31) (.leaf 30))) ((.splitK (.leaf 30) (.leaf 30))))))
def box : Box := ⟨2002500000000,2505000000000,1330128205,1442307692⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree266

namespace Borcea.ExteriorReplay.BoundedTree267
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2505000000000,2567812500000,1217948718,1442307692⟩ :=
  ⟨236,by decide +kernel,Bounded267.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2567812500000,2630625000000,1217948718,1442307692⟩ :=
  ⟨242,by decide +kernel,Bounded267.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2630625000000,2693437500000,1217948718,1442307692⟩ :=
  ⟨247,by decide +kernel,Bounded267.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2693437500000,2756250000000,1217948718,1442307692⟩ :=
  ⟨253,by decide +kernel,Bounded267.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2756250000000,2819062500000,1217948718,1442307692⟩ :=
  ⟨259,by decide +kernel,Bounded267.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2819062500000,2881875000000,1217948718,1442307692⟩ :=
  ⟨264,by decide +kernel,Bounded267.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2881875000000,2944687500000,1217948718,1442307692⟩ :=
  ⟨270,by decide +kernel,Bounded267.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2944687500000,3007500000000,1217948718,1442307692⟩ :=
  ⟨276,by decide +kernel,Bounded267.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 34) (.leaf 34))) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitK ((.splitK (.leaf 33) (.leaf 33))) ((.splitK (.leaf 33) (.leaf 33))))))
def box : Box := ⟨2505000000000,3007500000000,1217948718,1442307692⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree267

namespace Borcea.ExteriorReplay.BoundedTree268
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨3007500000000,3070312500000,1217948718,1442307692⟩ :=
  ⟨282,by decide +kernel,Bounded268.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨3070312500000,3133125000000,1217948718,1442307692⟩ :=
  ⟨287,by decide +kernel,Bounded268.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨3133125000000,3195937500000,1217948718,1442307692⟩ :=
  ⟨293,by decide +kernel,Bounded268.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3195937500000,3258750000000,1217948718,1442307692⟩ :=
  ⟨299,by decide +kernel,Bounded268.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3258750000000,3321562500000,1217948718,1442307692⟩ :=
  ⟨304,by decide +kernel,Bounded268.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3321562500000,3384375000000,1217948718,1442307692⟩ :=
  ⟨310,by decide +kernel,Bounded268.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3384375000000,3447187500000,1217948718,1442307692⟩ :=
  ⟨316,by decide +kernel,Bounded268.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨3447187500000,3510000000000,1217948718,1442307692⟩ :=
  ⟨322,by decide +kernel,Bounded268.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 32) (.leaf 32))) ((.splitK (.leaf 32) (.leaf 31))))) ((.splitK ((.splitK (.leaf 31) (.leaf 31))) ((.splitK (.leaf 31) (.leaf 30))))))
def box : Box := ⟨3007500000000,3510000000000,1217948718,1442307692⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree268

namespace Borcea.ExteriorReplay.BoundedTree269
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1500000000000,1531406250000,1442307692,1554487179⟩ :=
  ⟨142,by decide +kernel,Bounded269.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1531406250000,1562812500000,1442307692,1554487179⟩ :=
  ⟨145,by decide +kernel,Bounded269.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1562812500000,1594218750000,1442307692,1554487179⟩ :=
  ⟨148,by decide +kernel,Bounded269.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1594218750000,1625625000000,1442307692,1554487179⟩ :=
  ⟨151,by decide +kernel,Bounded269.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1625625000000,1657031250000,1442307692,1554487179⟩ :=
  ⟨154,by decide +kernel,Bounded269.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1657031250000,1688437500000,1442307692,1554487179⟩ :=
  ⟨156,by decide +kernel,Bounded269.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1688437500000,1719843750000,1442307692,1554487179⟩ :=
  ⟨159,by decide +kernel,Bounded269.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1719843750000,1751250000000,1442307692,1554487179⟩ :=
  ⟨163,by decide +kernel,Bounded269.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 33) (.leaf 33))) ((.splitK (.leaf 33) (.leaf 32))))) ((.splitK ((.splitK (.leaf 32) (.leaf 32))) ((.splitK (.leaf 32) (.leaf 31))))))
def box : Box := ⟨1500000000000,1751250000000,1442307692,1554487179⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree269

namespace Borcea.ExteriorReplay.BoundedTree270
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 39) ⟨1751250000000,1814062500000,1442307692,1554487179⟩ :=
  ⟨165,by decide +kernel,Bounded270.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 37) ⟨1814062500000,1876875000000,1442307692,1554487179⟩ :=
  ⟨171,by decide +kernel,Bounded270.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨1876875000000,1939687500000,1442307692,1554487179⟩ :=
  ⟨177,by decide +kernel,Bounded270.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 37) ⟨1939687500000,2002500000000,1442307692,1554487179⟩ :=
  ⟨182,by decide +kernel,Bounded270.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 39) (.leaf 37))) ((.splitK (.leaf 36) (.leaf 37))))
def box : Box := ⟨1751250000000,2002500000000,1442307692,1554487179⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree270

namespace Borcea.ExteriorReplay.BoundedTree271
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨2002500000000,2065312500000,1442307692,1554487179⟩ :=
  ⟨188,by decide +kernel,Bounded271.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨2065312500000,2128125000000,1442307692,1554487179⟩ :=
  ⟨193,by decide +kernel,Bounded271.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨2128125000000,2190937500000,1442307692,1554487179⟩ :=
  ⟨199,by decide +kernel,Bounded271.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2190937500000,2253750000000,1442307692,1554487179⟩ :=
  ⟨205,by decide +kernel,Bounded271.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2253750000000,2316562500000,1442307692,1554487179⟩ :=
  ⟨211,by decide +kernel,Bounded271.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2316562500000,2379375000000,1442307692,1554487179⟩ :=
  ⟨216,by decide +kernel,Bounded271.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2379375000000,2442187500000,1442307692,1554487179⟩ :=
  ⟨222,by decide +kernel,Bounded271.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2442187500000,2505000000000,1442307692,1554487179⟩ :=
  ⟨227,by decide +kernel,Bounded271.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 36) (.leaf 36))) ((.splitK (.leaf 35) (.leaf 34))))) ((.splitK ((.splitK (.leaf 34) (.leaf 34))) ((.splitK (.leaf 33) (.leaf 33))))))
def box : Box := ⟨2002500000000,2505000000000,1442307692,1554487179⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree271
