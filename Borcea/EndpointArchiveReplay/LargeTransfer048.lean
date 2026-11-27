import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large048
import Borcea.EndpointArchiveReplay.Large049
import Borcea.EndpointArchiveReplay.Large050
import Borcea.EndpointArchiveReplay.Large051
import Borcea.EndpointArchiveReplay.Large052
import Borcea.EndpointArchiveReplay.Large053
import Borcea.EndpointArchiveReplay.Large054
import Borcea.EndpointArchiveReplay.Large055

namespace Borcea.ExteriorReplay.LargeTree048
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨219375000000,220937500000,648958333,695312500⟩ :=
  ⟨25,by decide +kernel,Large048.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨219375000000,220156250000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large048.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨219375000000,219765625000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large048.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨219375000000,219765625000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large048.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨219765625000,220156250000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large048.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨219765625000,220156250000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large048.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨220156250000,220937500000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large048.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨220156250000,220546875000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large048.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨220156250000,220546875000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large048.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨220546875000,220937500000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large048.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨220546875000,220937500000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large048.l10⟩

def tree : Tree := (.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 34))) ((.splitY (.leaf 34) (.leaf 34))))))) ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 34))) ((.splitY (.leaf 34) (.leaf 34))))))))))
def box : Box := ⟨219375000000,220937500000,648958333,741666667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree048

namespace Borcea.ExteriorReplay.LargeTree049
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨220937500000,222500000000,648958333,695312500⟩ :=
  ⟨25,by decide +kernel,Large049.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨220937500000,221718750000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large049.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨220937500000,221328125000,718489583,741666667⟩ :=
  ⟨25,by decide +kernel,Large049.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨221328125000,221718750000,718489583,741666667⟩ :=
  ⟨25,by decide +kernel,Large049.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨221718750000,222500000000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large049.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨221718750000,222109375000,718489583,741666667⟩ :=
  ⟨25,by decide +kernel,Large049.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222109375000,222500000000,718489583,741666667⟩ :=
  ⟨25,by decide +kernel,Large049.l6⟩

def tree : Tree := (.splitY (.leaf 33) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨220937500000,222500000000,648958333,741666667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree049

namespace Borcea.ExteriorReplay.LargeTree050
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 20) ⟨222500000000,225625000000,0,376041667⟩ :=
  ⟨27,by decide +kernel,Large050.l0⟩

def tree : Tree := .leaf 20
def box : Box := ⟨222500000000,225625000000,0,376041667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree050

namespace Borcea.ExteriorReplay.LargeTree051
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 29) ⟨222500000000,225625000000,376041667,564062500⟩ :=
  ⟨26,by decide +kernel,Large051.l0⟩

def tree : Tree := .leaf 29
def box : Box := ⟨222500000000,225625000000,376041667,564062500⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree051

namespace Borcea.ExteriorReplay.LargeTree052
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨222500000000,225625000000,564062500,658072917⟩ :=
  ⟨25,by decide +kernel,Large052.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨222500000000,225625000000,564062500,658072917⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree052

namespace Borcea.ExteriorReplay.LargeTree053
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222500000000,224062500000,658072917,705078125⟩ :=
  ⟨25,by decide +kernel,Large053.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨222500000000,224062500000,658072917,705078125⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree053

namespace Borcea.ExteriorReplay.LargeTree054
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222500000000,223281250000,705078125,728580729⟩ :=
  ⟨25,by decide +kernel,Large054.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222500000000,222890625000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large054.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222500000000,222695312500,740332031,746207682⟩ :=
  ⟨25,by decide +kernel,Large054.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222500000000,222695312500,746207682,752083334⟩ :=
  ⟨25,by decide +kernel,Large054.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222695312500,222890625000,740332031,746207682⟩ :=
  ⟨25,by decide +kernel,Large054.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222695312500,222890625000,746207682,752083334⟩ :=
  ⟨25,by decide +kernel,Large054.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222890625000,223281250000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large054.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨222890625000,223085937500,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large054.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223085937500,223281250000,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large054.l8⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 34))) ((.splitY (.leaf 34) (.leaf 34))))))) ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨222500000000,223281250000,705078125,752083334⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨l7,l8⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree054

namespace Borcea.ExteriorReplay.LargeTree055
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223281250000,224062500000,705078125,728580729⟩ :=
  ⟨25,by decide +kernel,Large055.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223281250000,223671875000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large055.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223281250000,223476562500,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large055.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223476562500,223671875000,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large055.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223671875000,224062500000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large055.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223671875000,223867187500,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large055.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨223867187500,224062500000,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large055.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨223281250000,224062500000,705078125,752083334⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree055
