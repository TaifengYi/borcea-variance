import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large072
import Borcea.EndpointArchiveReplay.Large073
import Borcea.EndpointArchiveReplay.Large074
import Borcea.EndpointArchiveReplay.Large075
import Borcea.EndpointArchiveReplay.Large076
import Borcea.EndpointArchiveReplay.Large077
import Borcea.EndpointArchiveReplay.Large078
import Borcea.EndpointArchiveReplay.Large079

namespace Borcea.ExteriorReplay.LargeTree072
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨228750000000,229531250000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large072.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨228750000000,229531250000,721153846,745192308⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree072

namespace Borcea.ExteriorReplay.LargeTree073
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228750000000,229140625000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large073.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228750000000,228945312500,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large073.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228750000000,228847656250,763221154,766225962⟩ :=
  ⟨26,by decide +kernel,Large073.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228750000000,228847656250,766225962,769230770⟩ :=
  ⟨26,by decide +kernel,Large073.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228847656250,228945312500,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large073.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228945312500,229140625000,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large073.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨228945312500,229042968750,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large073.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229042968750,229140625000,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large073.l7⟩

def tree : Tree := (.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) (.leaf 35))) (.leaf 35))))) ((.splitY (.leaf 35) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨228750000000,229140625000,745192308,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree073

namespace Borcea.ExteriorReplay.LargeTree074
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229140625000,229531250000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large074.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229140625000,229335937500,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large074.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229140625000,229238281250,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large074.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229238281250,229335937500,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large074.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229335937500,229531250000,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large074.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229335937500,229433593750,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large074.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229433593750,229531250000,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large074.l6⟩

def tree : Tree := (.splitY (.leaf 35) ((.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 35) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨229140625000,229531250000,745192308,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree074

namespace Borcea.ExteriorReplay.LargeTree075
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨229531250000,230312500000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large075.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨229531250000,229921875000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large075.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229531250000,229726562500,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large075.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229531250000,229628906250,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large075.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229628906250,229726562500,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large075.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229726562500,229921875000,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large075.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229726562500,229921875000,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large075.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨229921875000,230312500000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large075.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229921875000,230117187500,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large075.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨229921875000,230117187500,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large075.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨230117187500,230312500000,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large075.l10⟩

private theorem l11 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨230117187500,230312500000,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large075.l11⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 35) (.leaf 35))))))) ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 35) (.leaf 35))) ((.splitY (.leaf 35) (.leaf 35))))))))))
def box : Box := ⟨229531250000,230312500000,721153846,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨⟨l8,l9⟩,⟨l10,l11⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree075

namespace Borcea.ExteriorReplay.LargeTree076
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨230312500000,231875000000,673076923,721153846⟩ :=
  ⟨26,by decide +kernel,Large076.l0⟩

def tree : Tree := .leaf 34
def box : Box := ⟨230312500000,231875000000,673076923,721153846⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree076

namespace Borcea.ExteriorReplay.LargeTree077
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨230312500000,231093750000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large077.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨230312500000,230703125000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large077.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨230312500000,230507812500,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large077.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨230312500000,230507812500,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large077.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨230507812500,230703125000,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large077.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨230507812500,230703125000,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large077.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨230703125000,231093750000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large077.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨230703125000,230898437500,757211539,763221154⟩ :=
  ⟨26,by decide +kernel,Large077.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨230703125000,230898437500,763221154,769230770⟩ :=
  ⟨26,by decide +kernel,Large077.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨230898437500,231093750000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large077.l9⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) ((.splitY (.leaf 34) (.leaf 35))))))) ((.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) (.leaf 35))) (.leaf 35))))))))
def box : Box := ⟨230312500000,231093750000,721153846,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree077

namespace Borcea.ExteriorReplay.LargeTree078
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨231093750000,231875000000,721153846,745192308⟩ :=
  ⟨26,by decide +kernel,Large078.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨231093750000,231484375000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large078.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨231093750000,231289062500,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large078.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨231289062500,231484375000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large078.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨231484375000,231875000000,745192308,757211539⟩ :=
  ⟨26,by decide +kernel,Large078.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨231484375000,231679687500,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large078.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨231679687500,231875000000,757211539,769230770⟩ :=
  ⟨26,by decide +kernel,Large078.l6⟩

def tree : Tree := (.splitY (.leaf 34) ((.splitK ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 34) ((.splitK (.leaf 35) (.leaf 35))))))))
def box : Box := ⟨231093750000,231875000000,721153846,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree078

namespace Borcea.ExteriorReplay.LargeTree079
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨231875000000,235000000000,576923077,673076923⟩ :=
  ⟨26,by decide +kernel,Large079.l0⟩

def tree : Tree := .leaf 33
def box : Box := ⟨231875000000,235000000000,576923077,673076923⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree079
