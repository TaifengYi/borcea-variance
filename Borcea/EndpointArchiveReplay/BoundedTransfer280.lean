import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded280
import Borcea.EndpointArchiveReplay.Bounded281
import Borcea.EndpointArchiveReplay.Bounded282
import Borcea.EndpointArchiveReplay.Bounded283

namespace Borcea.ExteriorReplay.BoundedTree280
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 40) ⟨1751250000000,1814062500000,1610576923,1666666667⟩ :=
  ⟨163,by decide +kernel,Bounded280.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 39) ⟨1814062500000,1876875000000,1610576923,1666666667⟩ :=
  ⟨169,by decide +kernel,Bounded280.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 38) ⟨1876875000000,1939687500000,1610576923,1666666667⟩ :=
  ⟨175,by decide +kernel,Bounded280.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 38) ⟨1939687500000,2002500000000,1610576923,1666666667⟩ :=
  ⟨180,by decide +kernel,Bounded280.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 40) (.leaf 39))) ((.splitK (.leaf 38) (.leaf 38))))
def box : Box := ⟨1751250000000,2002500000000,1610576923,1666666667⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree280

namespace Borcea.ExteriorReplay.BoundedTree281
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 37) ⟨2002500000000,2065312500000,1610576923,1666666667⟩ :=
  ⟨186,by decide +kernel,Bounded281.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨2065312500000,2128125000000,1610576923,1666666667⟩ :=
  ⟨191,by decide +kernel,Bounded281.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨2128125000000,2190937500000,1610576923,1666666667⟩ :=
  ⟨197,by decide +kernel,Bounded281.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨2190937500000,2253750000000,1610576923,1666666667⟩ :=
  ⟨203,by decide +kernel,Bounded281.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨2253750000000,2316562500000,1610576923,1666666667⟩ :=
  ⟨208,by decide +kernel,Bounded281.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2316562500000,2379375000000,1610576923,1666666667⟩ :=
  ⟨214,by decide +kernel,Bounded281.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2379375000000,2442187500000,1610576923,1666666667⟩ :=
  ⟨219,by decide +kernel,Bounded281.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2442187500000,2505000000000,1610576923,1666666667⟩ :=
  ⟨225,by decide +kernel,Bounded281.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 37) (.leaf 36))) ((.splitK (.leaf 36) (.leaf 35))))) ((.splitK ((.splitK (.leaf 35) (.leaf 34))) ((.splitK (.leaf 34) (.leaf 33))))))
def box : Box := ⟨2002500000000,2505000000000,1610576923,1666666667⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree281

namespace Borcea.ExteriorReplay.BoundedTree282
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨2505000000000,2567812500000,1554487179,1666666667⟩ :=
  ⟨231,by decide +kernel,Bounded282.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨2567812500000,2630625000000,1554487179,1666666667⟩ :=
  ⟨236,by decide +kernel,Bounded282.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2630625000000,2693437500000,1554487179,1666666667⟩ :=
  ⟨242,by decide +kernel,Bounded282.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2693437500000,2756250000000,1554487179,1666666667⟩ :=
  ⟨248,by decide +kernel,Bounded282.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2756250000000,2819062500000,1554487179,1666666667⟩ :=
  ⟨254,by decide +kernel,Bounded282.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2819062500000,2881875000000,1554487179,1666666667⟩ :=
  ⟨259,by decide +kernel,Bounded282.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2881875000000,2944687500000,1554487179,1666666667⟩ :=
  ⟨264,by decide +kernel,Bounded282.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2944687500000,3007500000000,1554487179,1666666667⟩ :=
  ⟨270,by decide +kernel,Bounded282.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 35) (.leaf 35))) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitK ((.splitK (.leaf 33) (.leaf 33))) ((.splitK (.leaf 33) (.leaf 32))))))
def box : Box := ⟨2505000000000,3007500000000,1554487179,1666666667⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree282

namespace Borcea.ExteriorReplay.BoundedTree283
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨3007500000000,3070312500000,1554487179,1666666667⟩ :=
  ⟨276,by decide +kernel,Bounded283.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨3070312500000,3133125000000,1554487179,1666666667⟩ :=
  ⟨281,by decide +kernel,Bounded283.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3133125000000,3195937500000,1554487179,1666666667⟩ :=
  ⟨287,by decide +kernel,Bounded283.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3195937500000,3258750000000,1554487179,1666666667⟩ :=
  ⟨293,by decide +kernel,Bounded283.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3258750000000,3321562500000,1554487179,1666666667⟩ :=
  ⟨298,by decide +kernel,Bounded283.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨3321562500000,3384375000000,1554487179,1666666667⟩ :=
  ⟨304,by decide +kernel,Bounded283.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨3384375000000,3447187500000,1554487179,1666666667⟩ :=
  ⟨310,by decide +kernel,Bounded283.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨3447187500000,3510000000000,1554487179,1666666667⟩ :=
  ⟨315,by decide +kernel,Bounded283.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 32) (.leaf 32))) ((.splitK (.leaf 31) (.leaf 31))))) ((.splitK ((.splitK (.leaf 31) (.leaf 31))) ((.splitK (.leaf 30) (.leaf 30))))))
def box : Box := ⟨3007500000000,3510000000000,1554487179,1666666667⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree283
