import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded040
import Borcea.EndpointArchiveReplay.Bounded041
import Borcea.EndpointArchiveReplay.Bounded042
import Borcea.EndpointArchiveReplay.Bounded043
import Borcea.EndpointArchiveReplay.Bounded044
import Borcea.EndpointArchiveReplay.Bounded045
import Borcea.EndpointArchiveReplay.Bounded046
import Borcea.EndpointArchiveReplay.Bounded047

namespace Borcea.ExteriorReplay.BoundedTree040
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291714843750,291953125000,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded040.l0⟩

def tree : Tree := .leaf 37
def box : Box := ⟨291714843750,291953125000,1062215545,1066941106⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree040

namespace Borcea.ExteriorReplay.BoundedTree041
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291714843750,291833984375,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded041.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291714843750,291774414062,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded041.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291714843750,291774414062,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded041.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291774414062,291833984375,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded041.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291774414062,291833984375,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded041.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291714843750,291833984375,1066941106,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree041

namespace Borcea.ExteriorReplay.BoundedTree042
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291833984375,291953125000,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded042.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291833984375,291893554687,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded042.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291833984375,291893554687,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded042.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291893554687,291953125000,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded042.l3⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) (.leaf 37))))
def box : Box := ⟨291833984375,291953125000,1066941106,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree042

namespace Borcea.ExteriorReplay.BoundedTree043
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291953125000,292429687500,1033862179,1052764423⟩ :=
  ⟨31,by decide +kernel,Bounded043.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292429687500,292906250000,1033862179,1052764423⟩ :=
  ⟨31,by decide +kernel,Bounded043.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291953125000,292906250000,1033862179,1052764423⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree043

namespace Borcea.ExteriorReplay.BoundedTree044
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291953125000,292191406250,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded044.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292191406250,292429687500,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded044.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291953125000,292429687500,1052764423,1062215545⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree044

namespace Borcea.ExteriorReplay.BoundedTree045
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291953125000,292191406250,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded045.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291953125000,292072265625,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded045.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291953125000,292012695312,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded045.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292012695312,292072265625,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded045.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292072265625,292191406250,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded045.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292072265625,292131835937,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded045.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292131835937,292191406250,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded045.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨291953125000,292191406250,1062215545,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree045

namespace Borcea.ExteriorReplay.BoundedTree046
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292191406250,292429687500,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded046.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292191406250,292310546875,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded046.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292191406250,292250976562,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded046.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292250976562,292310546875,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded046.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292310546875,292429687500,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded046.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292310546875,292429687500,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded046.l5⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨292191406250,292429687500,1062215545,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree046

namespace Borcea.ExteriorReplay.BoundedTree047
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292429687500,292906250000,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded047.l0⟩

def tree : Tree := .leaf 37
def box : Box := ⟨292429687500,292906250000,1052764423,1062215545⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree047
