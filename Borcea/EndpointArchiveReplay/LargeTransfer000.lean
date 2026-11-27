import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large000
import Borcea.EndpointArchiveReplay.Large001
import Borcea.EndpointArchiveReplay.Large002
import Borcea.EndpointArchiveReplay.Large003
import Borcea.EndpointArchiveReplay.Large004
import Borcea.EndpointArchiveReplay.Large005
import Borcea.EndpointArchiveReplay.Large006
import Borcea.EndpointArchiveReplay.Large007

namespace Borcea.ExteriorReplay.LargeTree000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 13) ⟨120000000000,120312500000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large000.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨120000000000,120312500000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large000.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨120000000000,120312500000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large000.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨120000000000,120312500000,408333333,437500000⟩ :=
  ⟨14,by decide +kernel,Large000.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨120000000000,120312500000,437500000,466666667⟩ :=
  ⟨14,by decide +kernel,Large000.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 13) ⟨120312500000,120625000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large000.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨120312500000,120625000000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large000.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨120312500000,120625000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large000.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨120312500000,120625000000,408333333,437500000⟩ :=
  ⟨15,by decide +kernel,Large000.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨120312500000,120625000000,437500000,466666667⟩ :=
  ⟨14,by decide +kernel,Large000.l9⟩

def tree : Tree := (.splitK ((.splitY (.leaf 13) ((.splitY (.leaf 22) ((.splitY (.leaf 24) ((.splitY (.leaf 28) (.leaf 30))))))))) ((.splitY (.leaf 13) ((.splitY (.leaf 22) ((.splitY (.leaf 25) ((.splitY (.leaf 26) (.leaf 30))))))))))
def box : Box := ⟨120000000000,120625000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨⟨l0,⟨l1,⟨l2,⟨l3,l4⟩⟩⟩⟩,⟨l5,⟨l6,⟨l7,⟨l8,l9⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree000

namespace Borcea.ExteriorReplay.LargeTree001
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 14) ⟨120625000000,121250000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large001.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨120625000000,121250000000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large001.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨120625000000,121250000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large001.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨120625000000,121250000000,408333333,437500000⟩ :=
  ⟨15,by decide +kernel,Large001.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨120625000000,121250000000,437500000,466666667⟩ :=
  ⟨15,by decide +kernel,Large001.l4⟩

def tree : Tree := (.splitY (.leaf 14) ((.splitY (.leaf 23) ((.splitY (.leaf 25) ((.splitY (.leaf 26) (.leaf 27))))))))
def box : Box := ⟨120625000000,121250000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨l1,⟨l2,⟨l3,l4⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree001

namespace Borcea.ExteriorReplay.LargeTree002
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 14) ⟨121250000000,121875000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large002.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨121250000000,121875000000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large002.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨121250000000,121875000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large002.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨121250000000,121875000000,408333333,437500000⟩ :=
  ⟨15,by decide +kernel,Large002.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨121250000000,121875000000,437500000,466666667⟩ :=
  ⟨15,by decide +kernel,Large002.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 14) ⟨121875000000,122500000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large002.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨121875000000,122500000000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large002.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨121875000000,122500000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large002.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨121875000000,122500000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large002.l8⟩

def tree : Tree := (.splitK ((.splitY (.leaf 14) ((.splitY (.leaf 23) ((.splitY (.leaf 25) ((.splitY (.leaf 26) (.leaf 27))))))))) ((.splitY (.leaf 14) ((.splitY (.leaf 23) ((.splitY (.leaf 25) (.leaf 28))))))))
def box : Box := ⟨121250000000,122500000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨⟨l0,⟨l1,⟨l2,⟨l3,l4⟩⟩⟩⟩,⟨l5,⟨l6,⟨l7,l8⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree002

namespace Borcea.ExteriorReplay.LargeTree003
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 14) ⟨122500000000,123750000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large003.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨122500000000,123750000000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large003.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨122500000000,123750000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large003.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨122500000000,123125000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large003.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨123125000000,123750000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large003.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 14) ⟨123750000000,125000000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large003.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨123750000000,125000000000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large003.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨123750000000,125000000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large003.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨123750000000,124375000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large003.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨124375000000,125000000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large003.l9⟩

def tree : Tree := (.splitK ((.splitY (.leaf 14) ((.splitY (.leaf 23) ((.splitY (.leaf 26) ((.splitK (.leaf 28) (.leaf 28))))))))) ((.splitY (.leaf 14) ((.splitY (.leaf 23) ((.splitY (.leaf 27) ((.splitK (.leaf 29) (.leaf 29))))))))))
def box : Box := ⟨122500000000,125000000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨⟨l0,⟨l1,⟨l2,⟨l3,l4⟩⟩⟩⟩,⟨l5,⟨l6,⟨l7,⟨l8,l9⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree003

namespace Borcea.ExteriorReplay.LargeTree004
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 16) ⟨125000000000,127500000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large004.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨125000000000,127500000000,233333333,350000000⟩ :=
  ⟨15,by decide +kernel,Large004.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨125000000000,126250000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large004.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨125000000000,125625000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large004.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨125625000000,126250000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large004.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨126250000000,127500000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large004.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨126250000000,127500000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large004.l6⟩

def tree : Tree := (.splitY (.leaf 16) ((.splitY (.leaf 24) ((.splitK ((.splitY (.leaf 27) ((.splitK (.leaf 29) (.leaf 29))))) ((.splitY (.leaf 27) (.leaf 30))))))))
def box : Box := ⟨125000000000,127500000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree004

namespace Borcea.ExteriorReplay.LargeTree005
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 18) ⟨127500000000,130000000000,0,233333333⟩ :=
  ⟨15,by decide +kernel,Large005.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨127500000000,130000000000,233333333,350000000⟩ :=
  ⟨16,by decide +kernel,Large005.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨127500000000,128750000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large005.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨127500000000,128125000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large005.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨128125000000,128750000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large005.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨128750000000,130000000000,350000000,408333333⟩ :=
  ⟨15,by decide +kernel,Large005.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨128750000000,130000000000,408333333,466666667⟩ :=
  ⟨15,by decide +kernel,Large005.l6⟩

def tree : Tree := (.splitY (.leaf 18) ((.splitY (.leaf 23) ((.splitK ((.splitY (.leaf 26) ((.splitK (.leaf 30) (.leaf 30))))) ((.splitY (.leaf 26) (.leaf 30))))))))
def box : Box := ⟨127500000000,130000000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree005

namespace Borcea.ExteriorReplay.LargeTree006
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 19) ⟨130000000000,132500000000,0,233333333⟩ :=
  ⟨16,by decide +kernel,Large006.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨130000000000,132500000000,233333333,350000000⟩ :=
  ⟨16,by decide +kernel,Large006.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨130000000000,131250000000,350000000,408333333⟩ :=
  ⟨16,by decide +kernel,Large006.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨130000000000,131250000000,408333333,466666667⟩ :=
  ⟨16,by decide +kernel,Large006.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨131250000000,132500000000,350000000,408333333⟩ :=
  ⟨16,by decide +kernel,Large006.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨131250000000,132500000000,408333333,466666667⟩ :=
  ⟨16,by decide +kernel,Large006.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 20) ⟨132500000000,135000000000,0,233333333⟩ :=
  ⟨16,by decide +kernel,Large006.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨132500000000,135000000000,233333333,350000000⟩ :=
  ⟨16,by decide +kernel,Large006.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨132500000000,133750000000,350000000,466666667⟩ :=
  ⟨16,by decide +kernel,Large006.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨133750000000,135000000000,350000000,466666667⟩ :=
  ⟨16,by decide +kernel,Large006.l9⟩

def tree : Tree := (.splitK ((.splitY (.leaf 19) ((.splitY (.leaf 24) ((.splitK ((.splitY (.leaf 25) (.leaf 27))) ((.splitY (.leaf 25) (.leaf 28))))))))) ((.splitY (.leaf 20) ((.splitY (.leaf 24) ((.splitK (.leaf 29) (.leaf 29))))))))
def box : Box := ⟨130000000000,135000000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨⟨l0,⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩⟩,⟨l6,⟨l7,⟨l8,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree006

namespace Borcea.ExteriorReplay.LargeTree007
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨135000000000,140000000000,0,233333333⟩ :=
  ⟨16,by decide +kernel,Large007.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨135000000000,137500000000,233333333,350000000⟩ :=
  ⟨16,by decide +kernel,Large007.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨135000000000,136250000000,350000000,466666667⟩ :=
  ⟨16,by decide +kernel,Large007.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨136250000000,137500000000,350000000,466666667⟩ :=
  ⟨16,by decide +kernel,Large007.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨137500000000,140000000000,233333333,350000000⟩ :=
  ⟨16,by decide +kernel,Large007.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨137500000000,138750000000,350000000,466666667⟩ :=
  ⟨16,by decide +kernel,Large007.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨138750000000,140000000000,350000000,466666667⟩ :=
  ⟨17,by decide +kernel,Large007.l6⟩

def tree : Tree := (.splitY (.leaf 23) ((.splitK ((.splitY (.leaf 23) ((.splitK (.leaf 30) (.leaf 30))))) ((.splitY (.leaf 24) ((.splitK (.leaf 30) (.leaf 22))))))))
def box : Box := ⟨135000000000,140000000000,0,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree007
