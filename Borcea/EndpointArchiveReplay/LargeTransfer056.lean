import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large056
import Borcea.EndpointArchiveReplay.Large057
import Borcea.EndpointArchiveReplay.Large058
import Borcea.EndpointArchiveReplay.Large059
import Borcea.EndpointArchiveReplay.Large060
import Borcea.EndpointArchiveReplay.Large061
import Borcea.EndpointArchiveReplay.Large062
import Borcea.EndpointArchiveReplay.Large063

namespace Borcea.ExteriorReplay.LargeTree056
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224062500000,225625000000,658072917,705078125⟩ :=
  ⟨25,by decide +kernel,Large056.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224062500000,224843750000,705078125,728580729⟩ :=
  ⟨25,by decide +kernel,Large056.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224062500000,224453125000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large056.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224062500000,224257812500,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large056.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224257812500,224453125000,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large056.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224453125000,224843750000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large056.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨224453125000,224843750000,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large056.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224843750000,225625000000,705078125,728580729⟩ :=
  ⟨25,by decide +kernel,Large056.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨224843750000,225234375000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large056.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨224843750000,225234375000,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large056.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨225234375000,225625000000,728580729,740332031⟩ :=
  ⟨25,by decide +kernel,Large056.l10⟩

private theorem l11 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225234375000,225625000000,740332031,752083334⟩ :=
  ⟨25,by decide +kernel,Large056.l11⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 34) (.leaf 35))))))) ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))))))
def box : Box := ⟨224062500000,225625000000,658072917,752083334⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨⟨l8,l9⟩,⟨l10,l11⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree056

namespace Borcea.ExteriorReplay.LargeTree057
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 20) ⟨225625000000,228750000000,0,381250000⟩ :=
  ⟨27,by decide +kernel,Large057.l0⟩

def tree : Tree := .leaf 20
def box : Box := ⟨225625000000,228750000000,0,381250000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree057

namespace Borcea.ExteriorReplay.LargeTree058
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 29) ⟨225625000000,228750000000,381250000,571875000⟩ :=
  ⟨26,by decide +kernel,Large058.l0⟩

def tree : Tree := .leaf 29
def box : Box := ⟨225625000000,228750000000,381250000,571875000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree058

namespace Borcea.ExteriorReplay.LargeTree059
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨225625000000,228750000000,571875000,667187500⟩ :=
  ⟨26,by decide +kernel,Large059.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨225625000000,228750000000,571875000,667187500⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree059

namespace Borcea.ExteriorReplay.LargeTree060
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨225625000000,227187500000,667187500,714843750⟩ :=
  ⟨26,by decide +kernel,Large060.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨225625000000,227187500000,667187500,714843750⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree060

namespace Borcea.ExteriorReplay.LargeTree061
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨225625000000,226406250000,714843750,738671875⟩ :=
  ⟨26,by decide +kernel,Large061.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨225625000000,226406250000,714843750,738671875⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree061

namespace Borcea.ExteriorReplay.LargeTree062
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨225625000000,226015625000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large062.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225625000000,225820312500,750585937,756542968⟩ :=
  ⟨25,by decide +kernel,Large062.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225625000000,225722656250,756542968,759521484⟩ :=
  ⟨25,by decide +kernel,Large062.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225625000000,225722656250,759521484,762500000⟩ :=
  ⟨25,by decide +kernel,Large062.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225722656250,225820312500,756542968,759521484⟩ :=
  ⟨25,by decide +kernel,Large062.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225722656250,225820312500,759521484,762500000⟩ :=
  ⟨25,by decide +kernel,Large062.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨225820312500,226015625000,750585937,756542968⟩ :=
  ⟨26,by decide +kernel,Large062.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225820312500,225917968750,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large062.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨225917968750,226015625000,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large062.l8⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) (.leaf 35))) ((.splitY (.leaf 35) (.leaf 35))))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨225625000000,226015625000,738671875,762500000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨l7,l8⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree062

namespace Borcea.ExteriorReplay.LargeTree063
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226015625000,226406250000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large063.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226015625000,226210937500,750585937,756542968⟩ :=
  ⟨26,by decide +kernel,Large063.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226015625000,226113281250,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large063.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226113281250,226210937500,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large063.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226210937500,226406250000,750585937,756542968⟩ :=
  ⟨26,by decide +kernel,Large063.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226210937500,226308593750,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large063.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226308593750,226406250000,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large063.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨226015625000,226406250000,738671875,762500000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree063
