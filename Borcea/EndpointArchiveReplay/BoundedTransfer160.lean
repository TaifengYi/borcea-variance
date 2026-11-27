import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded160
import Borcea.EndpointArchiveReplay.Bounded161
import Borcea.EndpointArchiveReplay.Bounded162
import Borcea.EndpointArchiveReplay.Bounded163
import Borcea.EndpointArchiveReplay.Bounded164
import Borcea.EndpointArchiveReplay.Bounded165
import Borcea.EndpointArchiveReplay.Bounded166
import Borcea.EndpointArchiveReplay.Bounded167

namespace Borcea.ExteriorReplay.BoundedTree160
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨436312500000,440601562500,1168990384,1368870192⟩ :=
  ⟨45,by decide +kernel,Bounded160.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨440601562500,444890625000,1168990384,1368870192⟩ :=
  ⟨45,by decide +kernel,Bounded160.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨444890625000,449179687500,1168990384,1368870192⟩ :=
  ⟨45,by decide +kernel,Bounded160.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨449179687500,453468750000,1168990384,1368870192⟩ :=
  ⟨46,by decide +kernel,Bounded160.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 37) (.leaf 37))) ((.splitK (.leaf 37) (.leaf 36))))
def box : Box := ⟨436312500000,453468750000,1168990384,1368870192⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree160

namespace Borcea.ExteriorReplay.BoundedTree161
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨436312500000,438457031250,1368870192,1468810096⟩ :=
  ⟨44,by decide +kernel,Bounded161.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨438457031250,440601562500,1368870192,1468810096⟩ :=
  ⟨44,by decide +kernel,Bounded161.l1⟩

def tree : Tree := (.splitK (.leaf 40) (.leaf 40))
def box : Box := ⟨436312500000,440601562500,1368870192,1468810096⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree161

namespace Borcea.ExteriorReplay.BoundedTree162
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨436312500000,438457031250,1468810096,1518780048⟩ :=
  ⟨44,by decide +kernel,Bounded162.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨436312500000,437384765625,1518780048,1543765024⟩ :=
  ⟨43,by decide +kernel,Bounded162.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨436312500000,437384765625,1543765024,1568750000⟩ :=
  ⟨43,by decide +kernel,Bounded162.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨437384765625,438457031250,1518780048,1543765024⟩ :=
  ⟨43,by decide +kernel,Bounded162.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨437384765625,438457031250,1543765024,1568750000⟩ :=
  ⟨43,by decide +kernel,Bounded162.l4⟩

def tree : Tree := (.splitY (.leaf 40) ((.splitK ((.splitY (.leaf 40) (.leaf 41))) ((.splitY (.leaf 40) (.leaf 41))))))
def box : Box := ⟨436312500000,438457031250,1468810096,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree162

namespace Borcea.ExteriorReplay.BoundedTree163
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨438457031250,440601562500,1468810096,1518780048⟩ :=
  ⟨44,by decide +kernel,Bounded163.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨438457031250,439529296875,1518780048,1543765024⟩ :=
  ⟨44,by decide +kernel,Bounded163.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨438457031250,439529296875,1543765024,1568750000⟩ :=
  ⟨43,by decide +kernel,Bounded163.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨439529296875,440601562500,1518780048,1543765024⟩ :=
  ⟨43,by decide +kernel,Bounded163.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨439529296875,440601562500,1543765024,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded163.l4⟩

def tree : Tree := (.splitY (.leaf 40) ((.splitK ((.splitY (.leaf 40) (.leaf 41))) ((.splitY (.leaf 41) (.leaf 41))))))
def box : Box := ⟨438457031250,440601562500,1468810096,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree163

namespace Borcea.ExteriorReplay.BoundedTree164
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨440601562500,444890625000,1368870192,1418840144⟩ :=
  ⟨44,by decide +kernel,Bounded164.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨440601562500,444890625000,1418840144,1468810096⟩ :=
  ⟨44,by decide +kernel,Bounded164.l1⟩

def tree : Tree := (.splitY (.leaf 41) (.leaf 40))
def box : Box := ⟨440601562500,444890625000,1368870192,1468810096⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree164

namespace Borcea.ExteriorReplay.BoundedTree165
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨440601562500,442746093750,1468810096,1518780048⟩ :=
  ⟨44,by decide +kernel,Bounded165.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨440601562500,441673828125,1518780048,1543765024⟩ :=
  ⟨44,by decide +kernel,Bounded165.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨440601562500,441673828125,1543765024,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded165.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨441673828125,442746093750,1518780048,1543765024⟩ :=
  ⟨44,by decide +kernel,Bounded165.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨441673828125,442746093750,1543765024,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded165.l4⟩

def tree : Tree := (.splitY (.leaf 40) ((.splitK ((.splitY (.leaf 41) (.leaf 40))) ((.splitY (.leaf 41) (.leaf 40))))))
def box : Box := ⟨440601562500,442746093750,1468810096,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree165

namespace Borcea.ExteriorReplay.BoundedTree166
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨442746093750,444890625000,1468810096,1518780048⟩ :=
  ⟨44,by decide +kernel,Bounded166.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨442746093750,443818359375,1518780048,1543765024⟩ :=
  ⟨44,by decide +kernel,Bounded166.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨442746093750,443818359375,1543765024,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded166.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨443818359375,444890625000,1518780048,1543765024⟩ :=
  ⟨44,by decide +kernel,Bounded166.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨443818359375,444890625000,1543765024,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded166.l4⟩

def tree : Tree := (.splitY (.leaf 41) ((.splitK ((.splitY (.leaf 41) (.leaf 40))) ((.splitY (.leaf 41) (.leaf 41))))))
def box : Box := ⟨442746093750,444890625000,1468810096,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree166

namespace Borcea.ExteriorReplay.BoundedTree167
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨444890625000,449179687500,1368870192,1468810096⟩ :=
  ⟨45,by decide +kernel,Bounded167.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨444890625000,447035156250,1468810096,1518780048⟩ :=
  ⟨44,by decide +kernel,Bounded167.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨444890625000,445962890625,1518780048,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded167.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨445962890625,447035156250,1518780048,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded167.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 41) ⟨447035156250,449179687500,1468810096,1518780048⟩ :=
  ⟨44,by decide +kernel,Bounded167.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨447035156250,448107421875,1518780048,1568750000⟩ :=
  ⟨44,by decide +kernel,Bounded167.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 40) ⟨448107421875,449179687500,1518780048,1568750000⟩ :=
  ⟨45,by decide +kernel,Bounded167.l6⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 41) ((.splitK (.leaf 39) (.leaf 40))))) ((.splitY (.leaf 41) ((.splitK (.leaf 40) (.leaf 40))))))))
def box : Box := ⟨444890625000,449179687500,1368870192,1568750000⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree167
