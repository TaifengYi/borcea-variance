import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded256
import Borcea.EndpointArchiveReplay.Bounded257
import Borcea.EndpointArchiveReplay.Bounded258
import Borcea.EndpointArchiveReplay.Bounded259
import Borcea.EndpointArchiveReplay.Bounded260
import Borcea.EndpointArchiveReplay.Bounded261
import Borcea.EndpointArchiveReplay.Bounded262
import Borcea.EndpointArchiveReplay.Bounded263

namespace Borcea.ExteriorReplay.BoundedTree256
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨1751250000000,1814062500000,769230769,993589743⟩ :=
  ⟨175,by decide +kernel,Bounded256.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨1814062500000,1876875000000,769230769,993589743⟩ :=
  ⟨181,by decide +kernel,Bounded256.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨1876875000000,1939687500000,769230769,993589743⟩ :=
  ⟨187,by decide +kernel,Bounded256.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 24) ⟨1939687500000,2002500000000,769230769,993589743⟩ :=
  ⟨193,by decide +kernel,Bounded256.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1751250000000,1814062500000,993589743,1217948718⟩ :=
  ⟨171,by decide +kernel,Bounded256.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1814062500000,1876875000000,993589743,1217948718⟩ :=
  ⟨177,by decide +kernel,Bounded256.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1876875000000,1939687500000,993589743,1217948718⟩ :=
  ⟨183,by decide +kernel,Bounded256.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨1939687500000,2002500000000,993589743,1217948718⟩ :=
  ⟨189,by decide +kernel,Bounded256.l7⟩

def tree : Tree := (.splitY ((.splitK ((.splitK (.leaf 25) (.leaf 25))) ((.splitK (.leaf 25) (.leaf 24))))) ((.splitK ((.splitK (.leaf 32) (.leaf 31))) ((.splitK (.leaf 31) (.leaf 30))))))
def box : Box := ⟨1751250000000,2002500000000,769230769,1217948718⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree256

namespace Borcea.ExteriorReplay.BoundedTree257
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 24) ⟨2002500000000,2065312500000,769230769,993589743⟩ :=
  ⟨199,by decide +kernel,Bounded257.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 24) ⟨2065312500000,2128125000000,769230769,993589743⟩ :=
  ⟨205,by decide +kernel,Bounded257.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 23) ⟨2128125000000,2190937500000,769230769,993589743⟩ :=
  ⟨211,by decide +kernel,Bounded257.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 23) ⟨2190937500000,2253750000000,769230769,993589743⟩ :=
  ⟨217,by decide +kernel,Bounded257.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 23) ⟨2253750000000,2316562500000,769230769,993589743⟩ :=
  ⟨223,by decide +kernel,Bounded257.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 22) ⟨2316562500000,2379375000000,769230769,993589743⟩ :=
  ⟨229,by decide +kernel,Bounded257.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 22) ⟨2379375000000,2442187500000,769230769,993589743⟩ :=
  ⟨235,by decide +kernel,Bounded257.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 22) ⟨2442187500000,2505000000000,769230769,993589743⟩ :=
  ⟨241,by decide +kernel,Bounded257.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 24) (.leaf 24))) ((.splitK (.leaf 23) (.leaf 23))))) ((.splitK ((.splitK (.leaf 23) (.leaf 22))) ((.splitK (.leaf 22) (.leaf 22))))))
def box : Box := ⟨2002500000000,2505000000000,769230769,993589743⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree257

namespace Borcea.ExteriorReplay.BoundedTree258
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨2002500000000,2065312500000,993589743,1217948718⟩ :=
  ⟨195,by decide +kernel,Bounded258.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2065312500000,2128125000000,993589743,1217948718⟩ :=
  ⟨200,by decide +kernel,Bounded258.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2128125000000,2190937500000,993589743,1217948718⟩ :=
  ⟨206,by decide +kernel,Bounded258.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2190937500000,2253750000000,993589743,1217948718⟩ :=
  ⟨212,by decide +kernel,Bounded258.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨2253750000000,2316562500000,993589743,1217948718⟩ :=
  ⟨218,by decide +kernel,Bounded258.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨2316562500000,2379375000000,993589743,1217948718⟩ :=
  ⟨224,by decide +kernel,Bounded258.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨2379375000000,2442187500000,993589743,1217948718⟩ :=
  ⟨229,by decide +kernel,Bounded258.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨2442187500000,2505000000000,993589743,1217948718⟩ :=
  ⟨235,by decide +kernel,Bounded258.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 29) (.leaf 31))) ((.splitK (.leaf 30) (.leaf 30))))) ((.splitK ((.splitK (.leaf 29) (.leaf 29))) ((.splitK (.leaf 29) (.leaf 29))))))
def box : Box := ⟨2002500000000,2505000000000,993589743,1217948718⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree258

namespace Borcea.ExteriorReplay.BoundedTree259
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 22) ⟨2505000000000,2567812500000,769230769,993589743⟩ :=
  ⟨247,by decide +kernel,Bounded259.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 21) ⟨2567812500000,2630625000000,769230769,993589743⟩ :=
  ⟨253,by decide +kernel,Bounded259.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨2630625000000,2756250000000,769230769,993589743⟩ :=
  ⟨263,by decide +kernel,Bounded259.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 28) ⟨2505000000000,2567812500000,993589743,1217948718⟩ :=
  ⟨241,by decide +kernel,Bounded259.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 28) ⟨2567812500000,2630625000000,993589743,1217948718⟩ :=
  ⟨247,by decide +kernel,Bounded259.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨2630625000000,2693437500000,993589743,1217948718⟩ :=
  ⟨253,by decide +kernel,Bounded259.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨2693437500000,2756250000000,993589743,1217948718⟩ :=
  ⟨259,by decide +kernel,Bounded259.l6⟩

def tree : Tree := (.splitY ((.splitK ((.splitK (.leaf 22) (.leaf 21))) (.leaf 25))) ((.splitK ((.splitK (.leaf 28) (.leaf 28))) ((.splitK (.leaf 27) (.leaf 27))))))
def box : Box := ⟨2505000000000,2756250000000,769230769,1217948718⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,l2⟩,⟨⟨l3,l4⟩,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree259

namespace Borcea.ExteriorReplay.BoundedTree260
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 24) ⟨2756250000000,2881875000000,769230769,993589743⟩ :=
  ⟨275,by decide +kernel,Bounded260.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 23) ⟨2881875000000,3007500000000,769230769,993589743⟩ :=
  ⟨287,by decide +kernel,Bounded260.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨2756250000000,2819062500000,993589743,1217948718⟩ :=
  ⟨265,by decide +kernel,Bounded260.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨2819062500000,2881875000000,993589743,1217948718⟩ :=
  ⟨271,by decide +kernel,Bounded260.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨2881875000000,2944687500000,993589743,1217948718⟩ :=
  ⟨277,by decide +kernel,Bounded260.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨2944687500000,3007500000000,993589743,1217948718⟩ :=
  ⟨282,by decide +kernel,Bounded260.l5⟩

def tree : Tree := (.splitY ((.splitK (.leaf 24) (.leaf 23))) ((.splitK ((.splitK (.leaf 27) (.leaf 26))) ((.splitK (.leaf 26) (.leaf 26))))))
def box : Box := ⟨2756250000000,3007500000000,769230769,1217948718⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree260

namespace Borcea.ExteriorReplay.BoundedTree261
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 23) ⟨3007500000000,3133125000000,769230769,993589743⟩ :=
  ⟨299,by decide +kernel,Bounded261.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 22) ⟨3133125000000,3258750000000,769230769,993589743⟩ :=
  ⟨311,by decide +kernel,Bounded261.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 23) ⟨3258750000000,3384375000000,769230769,993589743⟩ :=
  ⟨322,by decide +kernel,Bounded261.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 23) ⟨3384375000000,3510000000000,769230769,993589743⟩ :=
  ⟨334,by decide +kernel,Bounded261.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 23) (.leaf 22))) ((.splitK (.leaf 23) (.leaf 23))))
def box : Box := ⟨3007500000000,3510000000000,769230769,993589743⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree261

namespace Borcea.ExteriorReplay.BoundedTree262
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨3007500000000,3070312500000,993589743,1217948718⟩ :=
  ⟨288,by decide +kernel,Bounded262.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨3070312500000,3133125000000,993589743,1217948718⟩ :=
  ⟨294,by decide +kernel,Bounded262.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨3133125000000,3195937500000,993589743,1217948718⟩ :=
  ⟨300,by decide +kernel,Bounded262.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨3195937500000,3258750000000,993589743,1217948718⟩ :=
  ⟨306,by decide +kernel,Bounded262.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨3258750000000,3321562500000,993589743,1217948718⟩ :=
  ⟨311,by decide +kernel,Bounded262.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨3321562500000,3384375000000,993589743,1217948718⟩ :=
  ⟨317,by decide +kernel,Bounded262.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨3384375000000,3447187500000,993589743,1217948718⟩ :=
  ⟨323,by decide +kernel,Bounded262.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 25) ⟨3447187500000,3510000000000,993589743,1217948718⟩ :=
  ⟨329,by decide +kernel,Bounded262.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 26) (.leaf 26))) ((.splitK (.leaf 25) (.leaf 25))))) ((.splitK ((.splitK (.leaf 25) (.leaf 25))) ((.splitK (.leaf 25) (.leaf 25))))))
def box : Box := ⟨3007500000000,3510000000000,993589743,1217948718⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree262

namespace Borcea.ExteriorReplay.BoundedTree263
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨1500000000000,1531406250000,1217948718,1442307692⟩ :=
  ⟨144,by decide +kernel,Bounded263.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨1531406250000,1562812500000,1217948718,1442307692⟩ :=
  ⟨147,by decide +kernel,Bounded263.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1562812500000,1594218750000,1217948718,1442307692⟩ :=
  ⟨150,by decide +kernel,Bounded263.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1594218750000,1625625000000,1217948718,1442307692⟩ :=
  ⟨152,by decide +kernel,Bounded263.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1625625000000,1657031250000,1217948718,1442307692⟩ :=
  ⟨155,by decide +kernel,Bounded263.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1657031250000,1688437500000,1217948718,1442307692⟩ :=
  ⟨158,by decide +kernel,Bounded263.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1688437500000,1719843750000,1217948718,1442307692⟩ :=
  ⟨161,by decide +kernel,Bounded263.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1719843750000,1751250000000,1217948718,1442307692⟩ :=
  ⟨164,by decide +kernel,Bounded263.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 34) (.leaf 34))) ((.splitK (.leaf 33) (.leaf 33))))) ((.splitK ((.splitK (.leaf 33) (.leaf 33))) ((.splitK (.leaf 32) (.leaf 32))))))
def box : Box := ⟨1500000000000,1751250000000,1217948718,1442307692⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree263
