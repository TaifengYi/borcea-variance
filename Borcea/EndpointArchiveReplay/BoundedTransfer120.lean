import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded120
import Borcea.EndpointArchiveReplay.Bounded121
import Borcea.EndpointArchiveReplay.Bounded122
import Borcea.EndpointArchiveReplay.Bounded123
import Borcea.EndpointArchiveReplay.Bounded124
import Borcea.EndpointArchiveReplay.Bounded125
import Borcea.EndpointArchiveReplay.Bounded126
import Borcea.EndpointArchiveReplay.Bounded127

namespace Borcea.ExteriorReplay.BoundedTree120
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨348187500000,350093750000,1072307692,1122820513⟩ :=
  ⟨37,by decide +kernel,Bounded120.l0⟩

def tree : Tree := .leaf 38
def box : Box := ⟨348187500000,350093750000,1072307692,1122820513⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree120

namespace Borcea.ExteriorReplay.BoundedTree121
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨348187500000,349140625000,1122820513,1148076923⟩ :=
  ⟨37,by decide +kernel,Bounded121.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨348187500000,348664062500,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded121.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨348187500000,348664062500,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded121.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨348664062500,349140625000,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded121.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨348664062500,349140625000,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded121.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨348187500000,349140625000,1122820513,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree121

namespace Borcea.ExteriorReplay.BoundedTree122
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨349140625000,350093750000,1122820513,1148076923⟩ :=
  ⟨37,by decide +kernel,Bounded122.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨349140625000,349617187500,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded122.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨349140625000,349617187500,1160705128,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded122.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨349617187500,350093750000,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded122.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨349617187500,350093750000,1160705128,1173333334⟩ :=
  ⟨37,by decide +kernel,Bounded122.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨349140625000,350093750000,1122820513,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree122

namespace Borcea.ExteriorReplay.BoundedTree123
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨350093750000,352000000000,1072307692,1122820513⟩ :=
  ⟨37,by decide +kernel,Bounded123.l0⟩

def tree : Tree := .leaf 38
def box : Box := ⟨350093750000,352000000000,1072307692,1122820513⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree123

namespace Borcea.ExteriorReplay.BoundedTree124
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨350093750000,351046875000,1122820513,1148076923⟩ :=
  ⟨37,by decide +kernel,Bounded124.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨350093750000,350570312500,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded124.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨350093750000,350570312500,1160705128,1173333334⟩ :=
  ⟨37,by decide +kernel,Bounded124.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨350570312500,351046875000,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded124.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨350570312500,351046875000,1160705128,1173333334⟩ :=
  ⟨37,by decide +kernel,Bounded124.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨350093750000,351046875000,1122820513,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree124

namespace Borcea.ExteriorReplay.BoundedTree125
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨351046875000,352000000000,1122820513,1148076923⟩ :=
  ⟨37,by decide +kernel,Bounded125.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨351046875000,351523437500,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded125.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨351046875000,351523437500,1160705128,1173333334⟩ :=
  ⟨37,by decide +kernel,Bounded125.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨351523437500,352000000000,1148076923,1160705128⟩ :=
  ⟨37,by decide +kernel,Bounded125.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨351523437500,352000000000,1160705128,1173333334⟩ :=
  ⟨37,by decide +kernel,Bounded125.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨351046875000,352000000000,1122820513,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree125

namespace Borcea.ExteriorReplay.BoundedTree126
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 30) ⟨352000000000,358250000000,769230769,911923076⟩ :=
  ⟨38,by decide +kernel,Bounded126.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 35) ⟨352000000000,358250000000,911923076,1054615384⟩ :=
  ⟨37,by decide +kernel,Bounded126.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 29) ⟨358250000000,364500000000,769230769,911923076⟩ :=
  ⟨39,by decide +kernel,Bounded126.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 35) ⟨358250000000,364500000000,911923076,1054615384⟩ :=
  ⟨38,by decide +kernel,Bounded126.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨364500000000,370750000000,769230769,1054615384⟩ :=
  ⟨39,by decide +kernel,Bounded126.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨370750000000,377000000000,769230769,1054615384⟩ :=
  ⟨39,by decide +kernel,Bounded126.l5⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 30) (.leaf 35))) ((.splitY (.leaf 29) (.leaf 35))))) ((.splitK (.leaf 37) (.leaf 37))))
def box : Box := ⟨352000000000,377000000000,769230769,1054615384⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩

end Borcea.ExteriorReplay.BoundedTree126

namespace Borcea.ExteriorReplay.BoundedTree127
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 36) ⟨377000000000,383250000000,769230769,1054615384⟩ :=
  ⟨40,by decide +kernel,Bounded127.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 36) ⟨383250000000,389500000000,769230769,1054615384⟩ :=
  ⟨41,by decide +kernel,Bounded127.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 36) ⟨389500000000,395750000000,769230769,1054615384⟩ :=
  ⟨41,by decide +kernel,Bounded127.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 36) ⟨395750000000,402000000000,769230769,1054615384⟩ :=
  ⟨42,by decide +kernel,Bounded127.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 36) (.leaf 36))) ((.splitK (.leaf 36) (.leaf 36))))
def box : Box := ⟨377000000000,402000000000,769230769,1054615384⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree127
