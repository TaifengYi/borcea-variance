import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded248
import Borcea.EndpointArchiveReplay.Bounded249
import Borcea.EndpointArchiveReplay.Bounded250
import Borcea.EndpointArchiveReplay.Bounded251
import Borcea.EndpointArchiveReplay.Bounded252
import Borcea.EndpointArchiveReplay.Bounded253
import Borcea.EndpointArchiveReplay.Bounded254
import Borcea.EndpointArchiveReplay.Bounded255

namespace Borcea.ExteriorReplay.BoundedTree248
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 23) ⟨1225500000000,1259812500000,769230769,993589743⟩ :=
  ⟨124,by decide +kernel,Bounded248.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 29) ⟨1225500000000,1259812500000,993589743,1217948718⟩ :=
  ⟨121,by decide +kernel,Bounded248.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 22) ⟨1259812500000,1294125000000,769230769,993589743⟩ :=
  ⟨128,by decide +kernel,Bounded248.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 29) ⟨1259812500000,1294125000000,993589743,1217948718⟩ :=
  ⟨124,by decide +kernel,Bounded248.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨1294125000000,1362750000000,769230769,993589743⟩ :=
  ⟨133,by decide +kernel,Bounded248.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 28) ⟨1294125000000,1328437500000,993589743,1217948718⟩ :=
  ⟨128,by decide +kernel,Bounded248.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 28) ⟨1328437500000,1362750000000,993589743,1217948718⟩ :=
  ⟨131,by decide +kernel,Bounded248.l6⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 23) (.leaf 29))) ((.splitY (.leaf 22) (.leaf 29))))) ((.splitY (.leaf 25) ((.splitK (.leaf 28) (.leaf 28))))))
def box : Box := ⟨1225500000000,1362750000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree248

namespace Borcea.ExteriorReplay.BoundedTree249
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 26) ⟨1362750000000,1431375000000,769230769,993589743⟩ :=
  ⟨139,by decide +kernel,Bounded249.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 28) ⟨1362750000000,1397062500000,993589743,1217948718⟩ :=
  ⟨134,by decide +kernel,Bounded249.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 27) ⟨1397062500000,1431375000000,993589743,1217948718⟩ :=
  ⟨138,by decide +kernel,Bounded249.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨1431375000000,1500000000000,769230769,993589743⟩ :=
  ⟨146,by decide +kernel,Bounded249.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 27) ⟨1431375000000,1465687500000,993589743,1217948718⟩ :=
  ⟨141,by decide +kernel,Bounded249.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 27) ⟨1465687500000,1500000000000,993589743,1217948718⟩ :=
  ⟨144,by decide +kernel,Bounded249.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 26) ((.splitK (.leaf 28) (.leaf 27))))) ((.splitY (.leaf 25) ((.splitK (.leaf 27) (.leaf 27))))))
def box : Box := ⟨1362750000000,1500000000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree249

namespace Borcea.ExteriorReplay.BoundedTree250
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1225500000000,1259812500000,1217948718,1442307692⟩ :=
  ⟨119,by decide +kernel,Bounded250.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨1225500000000,1242656250000,1442307692,1666666667⟩ :=
  ⟨116,by decide +kernel,Bounded250.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨1242656250000,1259812500000,1442307692,1666666667⟩ :=
  ⟨117,by decide +kernel,Bounded250.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1259812500000,1294125000000,1217948718,1442307692⟩ :=
  ⟨122,by decide +kernel,Bounded250.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨1259812500000,1276968750000,1442307692,1666666667⟩ :=
  ⟨119,by decide +kernel,Bounded250.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1276968750000,1294125000000,1442307692,1666666667⟩ :=
  ⟨121,by decide +kernel,Bounded250.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 36) (.leaf 36))))) ((.splitY (.leaf 35) ((.splitK (.leaf 36) (.leaf 35))))))
def box : Box := ⟨1225500000000,1294125000000,1217948718,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree250

namespace Borcea.ExteriorReplay.BoundedTree251
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1294125000000,1328437500000,1217948718,1442307692⟩ :=
  ⟨125,by decide +kernel,Bounded251.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1294125000000,1311281250000,1442307692,1666666667⟩ :=
  ⟨122,by decide +kernel,Bounded251.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1311281250000,1328437500000,1442307692,1666666667⟩ :=
  ⟨124,by decide +kernel,Bounded251.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨1328437500000,1362750000000,1217948718,1442307692⟩ :=
  ⟨128,by decide +kernel,Bounded251.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1328437500000,1345593750000,1442307692,1666666667⟩ :=
  ⟨125,by decide +kernel,Bounded251.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1345593750000,1362750000000,1442307692,1666666667⟩ :=
  ⟨127,by decide +kernel,Bounded251.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))
def box : Box := ⟨1294125000000,1362750000000,1217948718,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree251

namespace Borcea.ExteriorReplay.BoundedTree252
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨1362750000000,1397062500000,1217948718,1442307692⟩ :=
  ⟨131,by decide +kernel,Bounded252.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨1397062500000,1431375000000,1217948718,1442307692⟩ :=
  ⟨134,by decide +kernel,Bounded252.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1362750000000,1379906250000,1442307692,1666666667⟩ :=
  ⟨128,by decide +kernel,Bounded252.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨1379906250000,1397062500000,1442307692,1666666667⟩ :=
  ⟨130,by decide +kernel,Bounded252.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨1397062500000,1431375000000,1442307692,1666666667⟩ :=
  ⟨132,by decide +kernel,Bounded252.l4⟩

def tree : Tree := (.splitY ((.splitK (.leaf 34) (.leaf 33))) ((.splitK ((.splitK (.leaf 35) (.leaf 35))) (.leaf 39))))
def box : Box := ⟨1362750000000,1431375000000,1217948718,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,l3⟩,l4⟩⟩

end Borcea.ExteriorReplay.BoundedTree252

namespace Borcea.ExteriorReplay.BoundedTree253
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨1431375000000,1465687500000,1217948718,1442307692⟩ :=
  ⟨138,by decide +kernel,Bounded253.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨1465687500000,1500000000000,1217948718,1442307692⟩ :=
  ⟨141,by decide +kernel,Bounded253.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨1431375000000,1465687500000,1442307692,1666666667⟩ :=
  ⟨135,by decide +kernel,Bounded253.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨1465687500000,1500000000000,1442307692,1666666667⟩ :=
  ⟨138,by decide +kernel,Bounded253.l3⟩

def tree : Tree := (.splitY ((.splitK (.leaf 33) (.leaf 33))) ((.splitK (.leaf 39) (.leaf 39))))
def box : Box := ⟨1431375000000,1500000000000,1217948718,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree253

namespace Borcea.ExteriorReplay.BoundedTree254
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨1500000000000,1562812500000,769230769,993589743⟩ :=
  ⟨151,by decide +kernel,Bounded254.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨1562812500000,1625625000000,769230769,993589743⟩ :=
  ⟨157,by decide +kernel,Bounded254.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨1625625000000,1688437500000,769230769,993589743⟩ :=
  ⟨163,by decide +kernel,Bounded254.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 26) ⟨1688437500000,1751250000000,769230769,993589743⟩ :=
  ⟨169,by decide +kernel,Bounded254.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 27) (.leaf 26))) ((.splitK (.leaf 26) (.leaf 26))))
def box : Box := ⟨1500000000000,1751250000000,769230769,993589743⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree254

namespace Borcea.ExteriorReplay.BoundedTree255
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (17/2500) true (.leaf 28) ⟨1500000000000,1531406250000,993589743,1217948718⟩ :=
  ⟨147,by decide +kernel,Bounded255.l0⟩

private theorem l1 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨1531406250000,1562812500000,993589743,1217948718⟩ :=
  ⟨150,by decide +kernel,Bounded255.l1⟩

private theorem l2 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨1562812500000,1594218750000,993589743,1217948718⟩ :=
  ⟨153,by decide +kernel,Bounded255.l2⟩

private theorem l3 : Certified 10 (11/20) (17/2500) true (.leaf 27) ⟨1594218750000,1625625000000,993589743,1217948718⟩ :=
  ⟨156,by decide +kernel,Bounded255.l3⟩

private theorem l4 : Certified 10 (11/20) (17/2500) true (.leaf 31) ⟨1625625000000,1688437500000,993589743,1217948718⟩ :=
  ⟨160,by decide +kernel,Bounded255.l4⟩

private theorem l5 : Certified 10 (11/20) (17/2500) true (.leaf 33) ⟨1688437500000,1751250000000,993589743,1217948718⟩ :=
  ⟨165,by decide +kernel,Bounded255.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 28) (.leaf 27))) ((.splitK (.leaf 27) (.leaf 27))))) ((.splitK (.leaf 31) (.leaf 33))))
def box : Box := ⟨1500000000000,1751250000000,993589743,1217948718⟩
theorem checked : Certified 10 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree255
