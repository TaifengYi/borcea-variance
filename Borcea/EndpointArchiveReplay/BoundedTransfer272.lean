import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded272
import Borcea.EndpointArchiveReplay.Bounded273
import Borcea.EndpointArchiveReplay.Bounded274
import Borcea.EndpointArchiveReplay.Bounded275
import Borcea.EndpointArchiveReplay.Bounded276
import Borcea.EndpointArchiveReplay.Bounded277
import Borcea.EndpointArchiveReplay.Bounded278
import Borcea.EndpointArchiveReplay.Bounded279

namespace Borcea.ExteriorReplay.BoundedTree272
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2505000000000,2567812500000,1442307692,1554487179⟩ :=
  ⟨233,by decide +kernel,Bounded272.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2567812500000,2630625000000,1442307692,1554487179⟩ :=
  ⟨239,by decide +kernel,Bounded272.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2630625000000,2693437500000,1442307692,1554487179⟩ :=
  ⟨245,by decide +kernel,Bounded272.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2693437500000,2756250000000,1442307692,1554487179⟩ :=
  ⟨250,by decide +kernel,Bounded272.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2756250000000,2819062500000,1442307692,1554487179⟩ :=
  ⟨256,by decide +kernel,Bounded272.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2819062500000,2881875000000,1442307692,1554487179⟩ :=
  ⟨262,by decide +kernel,Bounded272.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2881875000000,2944687500000,1442307692,1554487179⟩ :=
  ⟨267,by decide +kernel,Bounded272.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2944687500000,3007500000000,1442307692,1554487179⟩ :=
  ⟨273,by decide +kernel,Bounded272.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 32) (.leaf 32))) ((.splitK (.leaf 31) (.leaf 31))))) ((.splitK ((.splitK (.leaf 31) (.leaf 30))) ((.splitK (.leaf 30) (.leaf 30))))))
def box : Box := ⟨2505000000000,3007500000000,1442307692,1554487179⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree272

namespace Borcea.ExteriorReplay.BoundedTree273
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨3007500000000,3070312500000,1442307692,1554487179⟩ :=
  ⟨279,by decide +kernel,Bounded273.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨3070312500000,3133125000000,1442307692,1554487179⟩ :=
  ⟨285,by decide +kernel,Bounded273.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨3133125000000,3195937500000,1442307692,1554487179⟩ :=
  ⟨290,by decide +kernel,Bounded273.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 29) ⟨3195937500000,3258750000000,1442307692,1554487179⟩ :=
  ⟨296,by decide +kernel,Bounded273.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨3258750000000,3384375000000,1442307692,1554487179⟩ :=
  ⟨304,by decide +kernel,Bounded273.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨3384375000000,3510000000000,1442307692,1554487179⟩ :=
  ⟨315,by decide +kernel,Bounded273.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 29) (.leaf 29))) ((.splitK (.leaf 29) (.leaf 29))))) ((.splitK (.leaf 33) (.leaf 33))))
def box : Box := ⟨3007500000000,3510000000000,1442307692,1554487179⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree273

namespace Borcea.ExteriorReplay.BoundedTree274
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 39) ⟨1500000000000,1562812500000,1554487179,1582532051⟩ :=
  ⟨142,by decide +kernel,Bounded274.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 37) ⟨1562812500000,1625625000000,1554487179,1582532051⟩ :=
  ⟨148,by decide +kernel,Bounded274.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 38) ⟨1625625000000,1688437500000,1554487179,1582532051⟩ :=
  ⟨153,by decide +kernel,Bounded274.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨1688437500000,1751250000000,1554487179,1582532051⟩ :=
  ⟨159,by decide +kernel,Bounded274.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨1751250000000,1814062500000,1554487179,1582532051⟩ :=
  ⟨165,by decide +kernel,Bounded274.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨1814062500000,1876875000000,1554487179,1582532051⟩ :=
  ⟨170,by decide +kernel,Bounded274.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨1876875000000,1939687500000,1554487179,1582532051⟩ :=
  ⟨176,by decide +kernel,Bounded274.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨1939687500000,2002500000000,1554487179,1582532051⟩ :=
  ⟨182,by decide +kernel,Bounded274.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 39) (.leaf 37))) ((.splitK (.leaf 38) (.leaf 36))))) ((.splitK ((.splitK (.leaf 36) (.leaf 36))) ((.splitK (.leaf 35) (.leaf 34))))))
def box : Box := ⟨1500000000000,2002500000000,1554487179,1582532051⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree274

namespace Borcea.ExteriorReplay.BoundedTree275
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2002500000000,2065312500000,1554487179,1582532051⟩ :=
  ⟨187,by decide +kernel,Bounded275.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2065312500000,2128125000000,1554487179,1582532051⟩ :=
  ⟨193,by decide +kernel,Bounded275.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2128125000000,2190937500000,1554487179,1582532051⟩ :=
  ⟨199,by decide +kernel,Bounded275.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2190937500000,2253750000000,1554487179,1582532051⟩ :=
  ⟨204,by decide +kernel,Bounded275.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2253750000000,2316562500000,1554487179,1582532051⟩ :=
  ⟨210,by decide +kernel,Bounded275.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2316562500000,2379375000000,1554487179,1582532051⟩ :=
  ⟨216,by decide +kernel,Bounded275.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2379375000000,2442187500000,1554487179,1582532051⟩ :=
  ⟨222,by decide +kernel,Bounded275.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 30) ⟨2442187500000,2505000000000,1554487179,1582532051⟩ :=
  ⟨227,by decide +kernel,Bounded275.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 34) (.leaf 33))) ((.splitK (.leaf 32) (.leaf 32))))) ((.splitK ((.splitK (.leaf 31) (.leaf 31))) ((.splitK (.leaf 30) (.leaf 30))))))
def box : Box := ⟨2002500000000,2505000000000,1554487179,1582532051⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree275

namespace Borcea.ExteriorReplay.BoundedTree276
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1500000000000,1531406250000,1582532051,1610576923⟩ :=
  ⟨141,by decide +kernel,Bounded276.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨1531406250000,1562812500000,1582532051,1610576923⟩ :=
  ⟨144,by decide +kernel,Bounded276.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 40) ⟨1562812500000,1625625000000,1582532051,1610576923⟩ :=
  ⟨147,by decide +kernel,Bounded276.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 38) ⟨1625625000000,1688437500000,1582532051,1610576923⟩ :=
  ⟨153,by decide +kernel,Bounded276.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 38) ⟨1688437500000,1751250000000,1582532051,1610576923⟩ :=
  ⟨158,by decide +kernel,Bounded276.l4⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 33) (.leaf 32))) (.leaf 40))) ((.splitK (.leaf 38) (.leaf 38))))
def box : Box := ⟨1500000000000,1751250000000,1582532051,1610576923⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,l2⟩,⟨l3,l4⟩⟩

end Borcea.ExteriorReplay.BoundedTree276

namespace Borcea.ExteriorReplay.BoundedTree277
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 37) ⟨1751250000000,1814062500000,1582532051,1610576923⟩ :=
  ⟨164,by decide +kernel,Bounded277.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨1814062500000,1876875000000,1582532051,1610576923⟩ :=
  ⟨170,by decide +kernel,Bounded277.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 36) ⟨1876875000000,1939687500000,1582532051,1610576923⟩ :=
  ⟨175,by decide +kernel,Bounded277.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨1939687500000,2002500000000,1582532051,1610576923⟩ :=
  ⟨181,by decide +kernel,Bounded277.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 37) (.leaf 36))) ((.splitK (.leaf 36) (.leaf 35))))
def box : Box := ⟨1751250000000,2002500000000,1582532051,1610576923⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree277

namespace Borcea.ExteriorReplay.BoundedTree278
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2002500000000,2065312500000,1582532051,1610576923⟩ :=
  ⟨187,by decide +kernel,Bounded278.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨2065312500000,2128125000000,1582532051,1610576923⟩ :=
  ⟨192,by decide +kernel,Bounded278.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2128125000000,2190937500000,1582532051,1610576923⟩ :=
  ⟨198,by decide +kernel,Bounded278.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨2190937500000,2253750000000,1582532051,1610576923⟩ :=
  ⟨204,by decide +kernel,Bounded278.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2253750000000,2316562500000,1582532051,1610576923⟩ :=
  ⟨209,by decide +kernel,Bounded278.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 32) ⟨2316562500000,2379375000000,1582532051,1610576923⟩ :=
  ⟨215,by decide +kernel,Bounded278.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2379375000000,2442187500000,1582532051,1610576923⟩ :=
  ⟨221,by decide +kernel,Bounded278.l6⟩

private theorem l7 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨2442187500000,2505000000000,1582532051,1610576923⟩ :=
  ⟨226,by decide +kernel,Bounded278.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 34) (.leaf 34))) ((.splitK (.leaf 33) (.leaf 33))))) ((.splitK ((.splitK (.leaf 32) (.leaf 32))) ((.splitK (.leaf 31) (.leaf 31))))))
def box : Box := ⟨2002500000000,2505000000000,1582532051,1610576923⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree278

namespace Borcea.ExteriorReplay.BoundedTree279
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 35) ⟨1500000000000,1531406250000,1610576923,1666666667⟩ :=
  ⟨140,by decide +kernel,Bounded279.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨1531406250000,1562812500000,1610576923,1666666667⟩ :=
  ⟨144,by decide +kernel,Bounded279.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨1562812500000,1594218750000,1610576923,1666666667⟩ :=
  ⟨146,by decide +kernel,Bounded279.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 34) ⟨1594218750000,1625625000000,1610576923,1666666667⟩ :=
  ⟨149,by decide +kernel,Bounded279.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1625625000000,1657031250000,1610576923,1666666667⟩ :=
  ⟨152,by decide +kernel,Bounded279.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1657031250000,1688437500000,1610576923,1666666667⟩ :=
  ⟨155,by decide +kernel,Bounded279.l5⟩

private theorem l6 : Certified 10 (11/20) (17/2500) true (.leaf 39) ⟨1688437500000,1751250000000,1610576923,1666666667⟩ :=
  ⟨158,by decide +kernel,Bounded279.l6⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 35) (.leaf 34))) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitK ((.splitK (.leaf 33) (.leaf 33))) (.leaf 39))))
def box : Box := ⟨1500000000000,1751250000000,1610576923,1666666667⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,l6⟩⟩

end Borcea.ExteriorReplay.BoundedTree279
