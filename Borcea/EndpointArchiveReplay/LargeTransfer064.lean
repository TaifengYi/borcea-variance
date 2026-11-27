import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large064
import Borcea.EndpointArchiveReplay.Large065
import Borcea.EndpointArchiveReplay.Large066
import Borcea.EndpointArchiveReplay.Large067
import Borcea.EndpointArchiveReplay.Large068
import Borcea.EndpointArchiveReplay.Large069
import Borcea.EndpointArchiveReplay.Large070
import Borcea.EndpointArchiveReplay.Large071

namespace Borcea.ExteriorReplay.LargeTree064
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226406250000,227187500000,714843750,738671875⟩ :=
  ⟨26,by decide +kernel,Large064.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226406250000,226796875000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large064.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226406250000,226601562500,750585937,756542968⟩ :=
  ⟨26,by decide +kernel,Large064.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226406250000,226601562500,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large064.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226601562500,226796875000,750585937,756542968⟩ :=
  ⟨26,by decide +kernel,Large064.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226601562500,226796875000,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large064.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226796875000,227187500000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large064.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226796875000,226992187500,750585937,756542968⟩ :=
  ⟨26,by decide +kernel,Large064.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226796875000,226992187500,756542968,762500000⟩ :=
  ⟨25,by decide +kernel,Large064.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨226992187500,227187500000,750585937,756542968⟩ :=
  ⟨26,by decide +kernel,Large064.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨226992187500,227187500000,756542968,762500000⟩ :=
  ⟨26,by decide +kernel,Large064.l10⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))) ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))))))
def box : Box := ⟨226406250000,227187500000,714843750,762500000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree064

namespace Borcea.ExteriorReplay.LargeTree065
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨227187500000,228750000000,667187500,714843750⟩ :=
  ⟨26,by decide +kernel,Large065.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨227187500000,228750000000,667187500,714843750⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree065

namespace Borcea.ExteriorReplay.LargeTree066
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨227187500000,227968750000,714843750,738671875⟩ :=
  ⟨26,by decide +kernel,Large066.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨227187500000,227578125000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large066.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨227187500000,227382812500,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large066.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨227382812500,227578125000,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large066.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨227578125000,227968750000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large066.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨227578125000,227773437500,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large066.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨227773437500,227968750000,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large066.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨227187500000,227968750000,714843750,762500000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree066

namespace Borcea.ExteriorReplay.LargeTree067
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨227968750000,228750000000,714843750,738671875⟩ :=
  ⟨26,by decide +kernel,Large067.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨227968750000,228359375000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large067.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨227968750000,228164062500,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large067.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228164062500,228359375000,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large067.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨228359375000,228750000000,738671875,750585937⟩ :=
  ⟨26,by decide +kernel,Large067.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228359375000,228554687500,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large067.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228554687500,228750000000,750585937,762500000⟩ :=
  ⟨26,by decide +kernel,Large067.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨227968750000,228750000000,714843750,762500000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree067

namespace Borcea.ExteriorReplay.LargeTree068
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 22) ⟨228750000000,235000000000,0,384615385⟩ :=
  ⟨27,by decide +kernel,Large068.l0⟩

def tree : Tree := .leaf 22
def box : Box := ⟨228750000000,235000000000,0,384615385⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree068

namespace Borcea.ExteriorReplay.LargeTree069
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨228750000000,235000000000,384615385,576923077⟩ :=
  ⟨26,by decide +kernel,Large069.l0⟩

def tree : Tree := .leaf 32
def box : Box := ⟨228750000000,235000000000,384615385,576923077⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree069

namespace Borcea.ExteriorReplay.LargeTree070
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨228750000000,231875000000,576923077,673076923⟩ :=
  ⟨26,by decide +kernel,Large070.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨228750000000,231875000000,576923077,673076923⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree070

namespace Borcea.ExteriorReplay.LargeTree071
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨228750000000,230312500000,673076923,721153846⟩ :=
  ⟨26,by decide +kernel,Large071.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨228750000000,230312500000,673076923,721153846⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree071
