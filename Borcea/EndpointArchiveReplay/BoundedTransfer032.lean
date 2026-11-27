import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded032
import Borcea.EndpointArchiveReplay.Bounded033
import Borcea.EndpointArchiveReplay.Bounded034
import Borcea.EndpointArchiveReplay.Bounded035
import Borcea.EndpointArchiveReplay.Bounded036
import Borcea.EndpointArchiveReplay.Bounded037
import Borcea.EndpointArchiveReplay.Bounded038
import Borcea.EndpointArchiveReplay.Bounded039

namespace Borcea.ExteriorReplay.BoundedTree032
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291238281250,291297851562,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded032.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291297851562,291357421875,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded032.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291238281250,291357421875,1066941106,1069303886⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree032

namespace Borcea.ExteriorReplay.BoundedTree033
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291238281250,291297851562,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded033.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291238281250,291268066406,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded033.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291238281250,291253173828,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded033.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291253173828,291268066406,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded033.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291268066406,291297851562,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded033.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291268066406,291297851562,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded033.l5⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291238281250,291297851562,1069303886,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree033

namespace Borcea.ExteriorReplay.BoundedTree034
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291297851562,291357421875,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded034.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291297851562,291327636718,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded034.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291297851562,291327636718,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded034.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291327636718,291357421875,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded034.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291327636718,291357421875,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded034.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291297851562,291357421875,1069303886,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree034

namespace Borcea.ExteriorReplay.BoundedTree035
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291357421875,291476562500,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded035.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291357421875,291416992187,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded035.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291357421875,291387207031,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded035.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291357421875,291387207031,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded035.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291387207031,291416992187,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded035.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291416992187,291476562500,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded035.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291416992187,291446777343,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded035.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291446777343,291476562500,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded035.l7⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨291357421875,291476562500,1066941106,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree035

namespace Borcea.ExteriorReplay.BoundedTree036
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291476562500,291714843750,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded036.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291714843750,291953125000,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded036.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291476562500,291953125000,1052764423,1062215545⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree036

namespace Borcea.ExteriorReplay.BoundedTree037
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291476562500,291595703125,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded037.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291595703125,291714843750,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded037.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291476562500,291714843750,1062215545,1066941106⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree037

namespace Borcea.ExteriorReplay.BoundedTree038
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291476562500,291595703125,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded038.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291476562500,291536132812,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded038.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291476562500,291506347656,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded038.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291506347656,291536132812,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded038.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291536132812,291595703125,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded038.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291536132812,291565917968,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded038.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291565917968,291595703125,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded038.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨291476562500,291595703125,1066941106,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree038

namespace Borcea.ExteriorReplay.BoundedTree039
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291595703125,291714843750,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded039.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291595703125,291655273437,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded039.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291595703125,291625488281,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded039.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291625488281,291655273437,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded039.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291655273437,291714843750,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded039.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291655273437,291714843750,1070485276,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded039.l5⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291595703125,291714843750,1066941106,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree039
