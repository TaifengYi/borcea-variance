import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded048
import Borcea.EndpointArchiveReplay.Bounded049
import Borcea.EndpointArchiveReplay.Bounded050
import Borcea.EndpointArchiveReplay.Bounded051
import Borcea.EndpointArchiveReplay.Bounded052
import Borcea.EndpointArchiveReplay.Bounded053
import Borcea.EndpointArchiveReplay.Bounded054
import Borcea.EndpointArchiveReplay.Bounded055

namespace Borcea.ExteriorReplay.BoundedTree048
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292429687500,292667968750,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded048.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292429687500,292548828125,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded048.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292429687500,292548828125,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded048.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292548828125,292667968750,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded048.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292548828125,292667968750,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded048.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨292429687500,292667968750,1062215545,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree048

namespace Borcea.ExteriorReplay.BoundedTree049
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292667968750,292906250000,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded049.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292667968750,292787109375,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded049.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292667968750,292787109375,1069303886,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded049.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292787109375,292906250000,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded049.l3⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) (.leaf 37))))
def box : Box := ⟨292667968750,292906250000,1062215545,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree049

namespace Borcea.ExteriorReplay.BoundedTree050
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292906250000,293859375000,996057692,1033862179⟩ :=
  ⟨31,by decide +kernel,Bounded050.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293859375000,294812500000,996057692,1033862179⟩ :=
  ⟨32,by decide +kernel,Bounded050.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨292906250000,294812500000,996057692,1033862179⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree050

namespace Borcea.ExteriorReplay.BoundedTree051
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292906250000,293382812500,1033862179,1052764423⟩ :=
  ⟨31,by decide +kernel,Bounded051.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293382812500,293859375000,1033862179,1052764423⟩ :=
  ⟨31,by decide +kernel,Bounded051.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨292906250000,293859375000,1033862179,1052764423⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree051

namespace Borcea.ExteriorReplay.BoundedTree052
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292906250000,293382812500,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded052.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292906250000,293144531250,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded052.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨292906250000,293025390625,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded052.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293025390625,293144531250,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded052.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293144531250,293382812500,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded052.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293144531250,293263671875,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded052.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293263671875,293382812500,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded052.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨292906250000,293382812500,1052764423,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree052

namespace Borcea.ExteriorReplay.BoundedTree053
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293382812500,293859375000,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded053.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293382812500,293621093750,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded053.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293382812500,293501953125,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded053.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293501953125,293621093750,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded053.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293621093750,293859375000,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded053.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293621093750,293740234375,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded053.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293740234375,293859375000,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded053.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨293382812500,293859375000,1052764423,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree053

namespace Borcea.ExteriorReplay.BoundedTree054
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293859375000,294335937500,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded054.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294335937500,294812500000,1033862179,1052764423⟩ :=
  ⟨32,by decide +kernel,Bounded054.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨293859375000,294812500000,1033862179,1052764423⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree054

namespace Borcea.ExteriorReplay.BoundedTree055
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293859375000,294335937500,1052764423,1062215545⟩ :=
  ⟨32,by decide +kernel,Bounded055.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293859375000,294097656250,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded055.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨293859375000,294097656250,1066941106,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded055.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294097656250,294335937500,1062215545,1066941106⟩ :=
  ⟨32,by decide +kernel,Bounded055.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨294097656250,294335937500,1066941106,1071666667⟩ :=
  ⟨32,by decide +kernel,Bounded055.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨293859375000,294335937500,1052764423,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree055
