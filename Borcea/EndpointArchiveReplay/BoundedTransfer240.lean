import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded240
import Borcea.EndpointArchiveReplay.Bounded241
import Borcea.EndpointArchiveReplay.Bounded242
import Borcea.EndpointArchiveReplay.Bounded243
import Borcea.EndpointArchiveReplay.Bounded244
import Borcea.EndpointArchiveReplay.Bounded245
import Borcea.EndpointArchiveReplay.Bounded246
import Borcea.EndpointArchiveReplay.Bounded247

namespace Borcea.ExteriorReplay.BoundedTree240
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨813750000000,830906250000,1442307692,1554487179⟩ :=
  ⟨79,by decide +kernel,Bounded240.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨813750000000,830906250000,1554487179,1666666667⟩ :=
  ⟨78,by decide +kernel,Bounded240.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨830906250000,839484375000,1442307692,1666666667⟩ :=
  ⟨80,by decide +kernel,Bounded240.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨839484375000,848062500000,1442307692,1666666667⟩ :=
  ⟨81,by decide +kernel,Bounded240.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨848062500000,865218750000,1442307692,1554487179⟩ :=
  ⟨83,by decide +kernel,Bounded240.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨848062500000,865218750000,1554487179,1666666667⟩ :=
  ⟨82,by decide +kernel,Bounded240.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨865218750000,882375000000,1442307692,1554487179⟩ :=
  ⟨84,by decide +kernel,Bounded240.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨865218750000,882375000000,1554487179,1666666667⟩ :=
  ⟨83,by decide +kernel,Bounded240.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 36) (.leaf 39))) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitK ((.splitY (.leaf 35) (.leaf 38))) ((.splitY (.leaf 35) (.leaf 38))))))
def box : Box := ⟨813750000000,882375000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree240

namespace Borcea.ExteriorReplay.BoundedTree241
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨882375000000,899531250000,1442307692,1554487179⟩ :=
  ⟨86,by decide +kernel,Bounded241.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨882375000000,899531250000,1554487179,1666666667⟩ :=
  ⟨85,by decide +kernel,Bounded241.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨899531250000,916687500000,1442307692,1666666667⟩ :=
  ⟨86,by decide +kernel,Bounded241.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨916687500000,933843750000,1442307692,1666666667⟩ :=
  ⟨88,by decide +kernel,Bounded241.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨933843750000,951000000000,1442307692,1666666667⟩ :=
  ⟨89,by decide +kernel,Bounded241.l4⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 35) (.leaf 38))) (.leaf 40))) ((.splitK (.leaf 40) (.leaf 40))))
def box : Box := ⟨882375000000,951000000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,l2⟩,⟨l3,l4⟩⟩

end Borcea.ExteriorReplay.BoundedTree241

namespace Borcea.ExteriorReplay.BoundedTree242
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨951000000000,985312500000,769230769,993589743⟩ :=
  ⟨98,by decide +kernel,Bounded242.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨951000000000,985312500000,993589743,1217948718⟩ :=
  ⟨95,by decide +kernel,Bounded242.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨985312500000,1019625000000,769230769,993589743⟩ :=
  ⟨101,by decide +kernel,Bounded242.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨985312500000,1019625000000,993589743,1217948718⟩ :=
  ⟨98,by decide +kernel,Bounded242.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 26) ⟨1019625000000,1053937500000,769230769,993589743⟩ :=
  ⟨104,by decide +kernel,Bounded242.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨1019625000000,1053937500000,993589743,1217948718⟩ :=
  ⟨102,by decide +kernel,Bounded242.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 25) ⟨1053937500000,1088250000000,769230769,993589743⟩ :=
  ⟨107,by decide +kernel,Bounded242.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨1053937500000,1088250000000,993589743,1217948718⟩ :=
  ⟨104,by decide +kernel,Bounded242.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 25) (.leaf 33))) ((.splitY (.leaf 25) (.leaf 32))))) ((.splitK ((.splitY (.leaf 26) (.leaf 32))) ((.splitY (.leaf 25) (.leaf 34))))))
def box : Box := ⟨951000000000,1088250000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree242

namespace Borcea.ExteriorReplay.BoundedTree243
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 24) ⟨1088250000000,1122562500000,769230769,993589743⟩ :=
  ⟨111,by decide +kernel,Bounded243.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 31) ⟨1088250000000,1122562500000,993589743,1217948718⟩ :=
  ⟨108,by decide +kernel,Bounded243.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 24) ⟨1122562500000,1156875000000,769230769,993589743⟩ :=
  ⟨114,by decide +kernel,Bounded243.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 30) ⟨1122562500000,1156875000000,993589743,1217948718⟩ :=
  ⟨111,by decide +kernel,Bounded243.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 23) ⟨1156875000000,1191187500000,769230769,993589743⟩ :=
  ⟨118,by decide +kernel,Bounded243.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 30) ⟨1156875000000,1191187500000,993589743,1217948718⟩ :=
  ⟨115,by decide +kernel,Bounded243.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 23) ⟨1191187500000,1225500000000,769230769,993589743⟩ :=
  ⟨121,by decide +kernel,Bounded243.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 29) ⟨1191187500000,1225500000000,993589743,1217948718⟩ :=
  ⟨118,by decide +kernel,Bounded243.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 24) (.leaf 31))) ((.splitY (.leaf 24) (.leaf 30))))) ((.splitK ((.splitY (.leaf 23) (.leaf 30))) ((.splitY (.leaf 23) (.leaf 29))))))
def box : Box := ⟨1088250000000,1225500000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree243

namespace Borcea.ExteriorReplay.BoundedTree244
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨951000000000,968156250000,1217948718,1442307692⟩ :=
  ⟨93,by decide +kernel,Bounded244.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨968156250000,985312500000,1217948718,1442307692⟩ :=
  ⟨95,by decide +kernel,Bounded244.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨985312500000,1002468750000,1217948718,1442307692⟩ :=
  ⟨96,by decide +kernel,Bounded244.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨1002468750000,1019625000000,1217948718,1442307692⟩ :=
  ⟨98,by decide +kernel,Bounded244.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨1019625000000,1053937500000,1217948718,1442307692⟩ :=
  ⟨99,by decide +kernel,Bounded244.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨1053937500000,1088250000000,1217948718,1442307692⟩ :=
  ⟨103,by decide +kernel,Bounded244.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 33) (.leaf 33))) ((.splitK (.leaf 33) (.leaf 33))))) ((.splitK (.leaf 39) (.leaf 38))))
def box : Box := ⟨951000000000,1088250000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree244

namespace Borcea.ExteriorReplay.BoundedTree245
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨1088250000000,1122562500000,1217948718,1442307692⟩ :=
  ⟨105,by decide +kernel,Bounded245.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨1122562500000,1156875000000,1217948718,1442307692⟩ :=
  ⟨109,by decide +kernel,Bounded245.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨1156875000000,1191187500000,1217948718,1442307692⟩ :=
  ⟨112,by decide +kernel,Bounded245.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨1191187500000,1225500000000,1217948718,1442307692⟩ :=
  ⟨115,by decide +kernel,Bounded245.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 40) (.leaf 37))) ((.splitK (.leaf 36) (.leaf 36))))
def box : Box := ⟨1088250000000,1225500000000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree245

namespace Borcea.ExteriorReplay.BoundedTree246
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨951000000000,968156250000,1442307692,1666666667⟩ :=
  ⟨91,by decide +kernel,Bounded246.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨968156250000,985312500000,1442307692,1666666667⟩ :=
  ⟨93,by decide +kernel,Bounded246.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨985312500000,1002468750000,1442307692,1666666667⟩ :=
  ⟨94,by decide +kernel,Bounded246.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨1002468750000,1019625000000,1442307692,1666666667⟩ :=
  ⟨96,by decide +kernel,Bounded246.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨1019625000000,1036781250000,1442307692,1666666667⟩ :=
  ⟨97,by decide +kernel,Bounded246.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨1036781250000,1053937500000,1442307692,1666666667⟩ :=
  ⟨99,by decide +kernel,Bounded246.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨1053937500000,1071093750000,1442307692,1666666667⟩ :=
  ⟨100,by decide +kernel,Bounded246.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨1071093750000,1088250000000,1442307692,1666666667⟩ :=
  ⟨102,by decide +kernel,Bounded246.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 39) (.leaf 39))) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitK ((.splitK (.leaf 38) (.leaf 38))) ((.splitK (.leaf 38) (.leaf 38))))))
def box : Box := ⟨951000000000,1088250000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree246

namespace Borcea.ExteriorReplay.BoundedTree247
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨1088250000000,1105406250000,1442307692,1666666667⟩ :=
  ⟨103,by decide +kernel,Bounded247.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨1105406250000,1122562500000,1442307692,1666666667⟩ :=
  ⟨105,by decide +kernel,Bounded247.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨1122562500000,1139718750000,1442307692,1666666667⟩ :=
  ⟨106,by decide +kernel,Bounded247.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨1139718750000,1156875000000,1442307692,1666666667⟩ :=
  ⟨108,by decide +kernel,Bounded247.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨1156875000000,1174031250000,1442307692,1666666667⟩ :=
  ⟨110,by decide +kernel,Bounded247.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨1174031250000,1191187500000,1442307692,1666666667⟩ :=
  ⟨111,by decide +kernel,Bounded247.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨1191187500000,1208343750000,1442307692,1666666667⟩ :=
  ⟨113,by decide +kernel,Bounded247.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨1208343750000,1225500000000,1442307692,1666666667⟩ :=
  ⟨114,by decide +kernel,Bounded247.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 38) (.leaf 39))) ((.splitK (.leaf 40) (.leaf 38))))) ((.splitK ((.splitK (.leaf 37) (.leaf 37))) ((.splitK (.leaf 36) (.leaf 36))))))
def box : Box := ⟨1088250000000,1225500000000,1442307692,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree247
