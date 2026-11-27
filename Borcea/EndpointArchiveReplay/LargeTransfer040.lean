import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large040
import Borcea.EndpointArchiveReplay.Large041
import Borcea.EndpointArchiveReplay.Large042
import Borcea.EndpointArchiveReplay.Large043
import Borcea.EndpointArchiveReplay.Large044
import Borcea.EndpointArchiveReplay.Large045
import Borcea.EndpointArchiveReplay.Large046
import Borcea.EndpointArchiveReplay.Large047

namespace Borcea.ExteriorReplay.LargeTree040
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216250000000,217031250000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large040.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨216250000000,217031250000,695312500,718489583⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree040

namespace Borcea.ExteriorReplay.LargeTree041
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216250000000,216640625000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large041.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216250000000,216445312500,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large041.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216250000000,216347656250,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large041.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216347656250,216445312500,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large041.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216445312500,216640625000,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large041.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216445312500,216542968750,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large041.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216542968750,216640625000,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large041.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨216250000000,216640625000,718489583,741666667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree041

namespace Borcea.ExteriorReplay.LargeTree042
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216640625000,217031250000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large042.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216640625000,216835937500,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large042.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216640625000,216738281250,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large042.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216738281250,216835937500,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large042.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216835937500,217031250000,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large042.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216835937500,216933593750,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large042.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨216933593750,217031250000,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large042.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨216640625000,217031250000,718489583,741666667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree042

namespace Borcea.ExteriorReplay.LargeTree043
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217031250000,217812500000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large043.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217031250000,217421875000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large043.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217031250000,217226562500,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large043.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217031250000,217226562500,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large043.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217226562500,217421875000,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large043.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217226562500,217421875000,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large043.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217421875000,217812500000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large043.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217421875000,217617187500,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large043.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217421875000,217617187500,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large043.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217617187500,217812500000,730078125,735872396⟩ :=
  ⟨25,by decide +kernel,Large043.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217617187500,217812500000,735872396,741666667⟩ :=
  ⟨25,by decide +kernel,Large043.l10⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 34))) ((.splitY (.leaf 34) (.leaf 34))))))) ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 34))) ((.splitY (.leaf 34) (.leaf 34))))))))))
def box : Box := ⟨217031250000,217812500000,695312500,741666667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree043

namespace Borcea.ExteriorReplay.LargeTree044
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨217812500000,219375000000,648958333,695312500⟩ :=
  ⟨25,by decide +kernel,Large044.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨217812500000,219375000000,648958333,695312500⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree044

namespace Borcea.ExteriorReplay.LargeTree045
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217812500000,218593750000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large045.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217812500000,218203125000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large045.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨217812500000,218007812500,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large045.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218007812500,218203125000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large045.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218203125000,218593750000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large045.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218203125000,218398437500,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large045.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218398437500,218593750000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large045.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨217812500000,218593750000,695312500,741666667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree045

namespace Borcea.ExteriorReplay.LargeTree046
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218593750000,219375000000,695312500,718489583⟩ :=
  ⟨25,by decide +kernel,Large046.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218593750000,218984375000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large046.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218593750000,218789062500,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large046.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218789062500,218984375000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large046.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218984375000,219375000000,718489583,730078125⟩ :=
  ⟨25,by decide +kernel,Large046.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨218984375000,219179687500,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large046.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨219179687500,219375000000,730078125,741666667⟩ :=
  ⟨25,by decide +kernel,Large046.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))) ((.splitY (.leaf 34) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨218593750000,219375000000,695312500,741666667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree046

namespace Borcea.ExteriorReplay.LargeTree047
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨219375000000,222500000000,556250000,648958333⟩ :=
  ⟨25,by decide +kernel,Large047.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨219375000000,222500000000,556250000,648958333⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree047
