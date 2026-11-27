import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded168
import Borcea.EndpointArchiveReplay.Bounded169
import Borcea.EndpointArchiveReplay.Bounded170
import Borcea.EndpointArchiveReplay.Bounded171
import Borcea.EndpointArchiveReplay.Bounded172
import Borcea.EndpointArchiveReplay.Bounded173
import Borcea.EndpointArchiveReplay.Bounded174
import Borcea.EndpointArchiveReplay.Bounded175

namespace Borcea.ExteriorReplay.BoundedTree168
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨449179687500,453468750000,1368870192,1468810096⟩ :=
  ⟨45,by decide +kernel,Bounded168.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨449179687500,451324218750,1468810096,1518780048⟩ :=
  ⟨44,by decide +kernel,Bounded168.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨449179687500,450251953125,1518780048,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded168.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨450251953125,451324218750,1518780048,1568750000⟩ :=
  ⟨45,by decide +kernel,Bounded168.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨451324218750,453468750000,1468810096,1518780048⟩ :=
  ⟨45,by decide +kernel,Bounded168.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨451324218750,452396484375,1518780048,1568750000⟩ :=
  ⟨45,by decide +kernel,Bounded168.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨452396484375,453468750000,1518780048,1568750000⟩ :=
  ⟨45,by decide +kernel,Bounded168.l6⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 41) ((.splitK (.leaf 41) (.leaf 41))))) ((.splitY (.leaf 41) ((.splitK (.leaf 41) (.leaf 41))))))))
def box : Box := ⟨449179687500,453468750000,1368870192,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree168

namespace Borcea.ExteriorReplay.BoundedTree169
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨453468750000,457757812500,1168990384,1368870192⟩ :=
  ⟨46,by decide +kernel,Bounded169.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨457757812500,462046875000,1168990384,1368870192⟩ :=
  ⟨47,by decide +kernel,Bounded169.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨462046875000,470625000000,1168990384,1268930288⟩ :=
  ⟨48,by decide +kernel,Bounded169.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨462046875000,470625000000,1268930288,1368870192⟩ :=
  ⟨47,by decide +kernel,Bounded169.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 36) (.leaf 36))) ((.splitY (.leaf 33) (.leaf 36))))
def box : Box := ⟨453468750000,470625000000,1168990384,1368870192⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree169

namespace Borcea.ExteriorReplay.BoundedTree170
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨453468750000,457757812500,1368870192,1468810096⟩ :=
  ⟨46,by decide +kernel,Bounded170.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨453468750000,455613281250,1468810096,1518780048⟩ :=
  ⟨46,by decide +kernel,Bounded170.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨453468750000,454541015625,1518780048,1568750000⟩ :=
  ⟨45,by decide +kernel,Bounded170.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨454541015625,455613281250,1518780048,1568750000⟩ :=
  ⟨45,by decide +kernel,Bounded170.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨455613281250,457757812500,1468810096,1518780048⟩ :=
  ⟨46,by decide +kernel,Bounded170.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨455613281250,457757812500,1518780048,1568750000⟩ :=
  ⟨46,by decide +kernel,Bounded170.l5⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 41) (.leaf 41))))) ((.splitY (.leaf 37) (.leaf 39))))))
def box : Box := ⟨453468750000,457757812500,1368870192,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree170

namespace Borcea.ExteriorReplay.BoundedTree171
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨457757812500,462046875000,1368870192,1468810096⟩ :=
  ⟨46,by decide +kernel,Bounded171.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨457757812500,459902343750,1468810096,1518780048⟩ :=
  ⟨46,by decide +kernel,Bounded171.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨457757812500,459902343750,1518780048,1568750000⟩ :=
  ⟨46,by decide +kernel,Bounded171.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨459902343750,462046875000,1468810096,1518780048⟩ :=
  ⟨46,by decide +kernel,Bounded171.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨459902343750,462046875000,1518780048,1568750000⟩ :=
  ⟨46,by decide +kernel,Bounded171.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 39))) ((.splitY (.leaf 37) (.leaf 38))))))
def box : Box := ⟨457757812500,462046875000,1368870192,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree171

namespace Borcea.ExteriorReplay.BoundedTree172
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨462046875000,466335937500,1368870192,1468810096⟩ :=
  ⟨47,by decide +kernel,Bounded172.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨466335937500,470625000000,1368870192,1468810096⟩ :=
  ⟨47,by decide +kernel,Bounded172.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨462046875000,470625000000,1368870192,1468810096⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree172

namespace Borcea.ExteriorReplay.BoundedTree173
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨462046875000,464191406250,1468810096,1518780048⟩ :=
  ⟨46,by decide +kernel,Bounded173.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨462046875000,464191406250,1518780048,1568750000⟩ :=
  ⟨46,by decide +kernel,Bounded173.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨464191406250,466335937500,1468810096,1518780048⟩ :=
  ⟨47,by decide +kernel,Bounded173.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨464191406250,466335937500,1518780048,1568750000⟩ :=
  ⟨47,by decide +kernel,Bounded173.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨466335937500,468480468750,1468810096,1518780048⟩ :=
  ⟨47,by decide +kernel,Bounded173.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨466335937500,468480468750,1518780048,1568750000⟩ :=
  ⟨47,by decide +kernel,Bounded173.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨468480468750,470625000000,1468810096,1518780048⟩ :=
  ⟨47,by decide +kernel,Bounded173.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨468480468750,470625000000,1518780048,1568750000⟩ :=
  ⟨47,by decide +kernel,Bounded173.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))))
def box : Box := ⟨462046875000,470625000000,1468810096,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree173

namespace Borcea.ExteriorReplay.BoundedTree174
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 30) ⟨470625000000,487781250000,769230769,993589743⟩ :=
  ⟨50,by decide +kernel,Bounded174.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨470625000000,479203125000,993589743,1217948718⟩ :=
  ⟨49,by decide +kernel,Bounded174.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨479203125000,487781250000,993589743,1217948718⟩ :=
  ⟨50,by decide +kernel,Bounded174.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 29) ⟨487781250000,504937500000,769230769,993589743⟩ :=
  ⟨52,by decide +kernel,Bounded174.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 33) ⟨487781250000,496359375000,993589743,1217948718⟩ :=
  ⟨51,by decide +kernel,Bounded174.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨496359375000,504937500000,993589743,1217948718⟩ :=
  ⟨52,by decide +kernel,Bounded174.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 30) ((.splitK (.leaf 33) (.leaf 33))))) ((.splitY (.leaf 29) ((.splitK (.leaf 33) (.leaf 32))))))
def box : Box := ⟨470625000000,504937500000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree174

namespace Borcea.ExteriorReplay.BoundedTree175
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 29) ⟨504937500000,522093750000,769230769,993589743⟩ :=
  ⟨53,by decide +kernel,Bounded175.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨504937500000,513515625000,993589743,1217948718⟩ :=
  ⟨52,by decide +kernel,Bounded175.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 32) ⟨513515625000,522093750000,993589743,1217948718⟩ :=
  ⟨53,by decide +kernel,Bounded175.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 28) ⟨522093750000,539250000000,769230769,993589743⟩ :=
  ⟨55,by decide +kernel,Bounded175.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨522093750000,539250000000,993589743,1217948718⟩ :=
  ⟨54,by decide +kernel,Bounded175.l4⟩

def tree : Tree := (.splitK ((.splitY (.leaf 29) ((.splitK (.leaf 32) (.leaf 32))))) ((.splitY (.leaf 28) (.leaf 36))))
def box : Box := ⟨504937500000,539250000000,769230769,1217948718⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,l4⟩⟩

end Borcea.ExteriorReplay.BoundedTree175
