import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded024
import Borcea.EndpointArchiveReplay.Bounded025
import Borcea.EndpointArchiveReplay.Bounded026
import Borcea.EndpointArchiveReplay.Bounded027
import Borcea.EndpointArchiveReplay.Bounded028
import Borcea.EndpointArchiveReplay.Bounded029
import Borcea.EndpointArchiveReplay.Bounded030
import Borcea.EndpointArchiveReplay.Bounded031

namespace Borcea.ExteriorReplay.BoundedTree024
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291059570312,291089355468,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded024.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291089355468,291119140625,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded024.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291059570312,291119140625,1069303886,1070485276⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree024

namespace Borcea.ExteriorReplay.BoundedTree025
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291059570312,291089355468,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded025.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291059570312,291074462890,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded025.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291059570312,291067016601,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded025.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291067016601,291074462890,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded025.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291074462890,291089355468,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded025.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291074462890,291081909179,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded025.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291081909179,291089355468,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded025.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨291059570312,291089355468,1070485276,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree025

namespace Borcea.ExteriorReplay.BoundedTree026
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291089355468,291119140625,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded026.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291089355468,291104248046,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded026.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291089355468,291104248046,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded026.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291104248046,291119140625,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded026.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291104248046,291119140625,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded026.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291089355468,291119140625,1070485276,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree026

namespace Borcea.ExteriorReplay.BoundedTree027
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291119140625,291178710937,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded027.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291178710937,291238281250,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded027.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291119140625,291238281250,1066941106,1069303886⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree027

namespace Borcea.ExteriorReplay.BoundedTree028
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291119140625,291178710937,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded028.l0⟩

def tree : Tree := .leaf 37
def box : Box := ⟨291119140625,291178710937,1069303886,1070485276⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree028

namespace Borcea.ExteriorReplay.BoundedTree029
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291119140625,291148925781,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded029.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291119140625,291134033203,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded029.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291119140625,291134033203,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded029.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291134033203,291148925781,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded029.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291134033203,291148925781,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded029.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291148925781,291178710937,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded029.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291148925781,291163818359,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded029.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291163818359,291178710937,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded029.l7⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291119140625,291178710937,1070485276,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree029

namespace Borcea.ExteriorReplay.BoundedTree030
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291178710937,291238281250,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded030.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291178710937,291208496093,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded030.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291178710937,291193603515,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded030.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291193603515,291208496093,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded030.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291208496093,291238281250,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded030.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291208496093,291223388671,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded030.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291223388671,291238281250,1071075971,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded030.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨291178710937,291238281250,1069303886,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree030

namespace Borcea.ExteriorReplay.BoundedTree031
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291238281250,291357421875,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded031.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291357421875,291476562500,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded031.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291238281250,291476562500,1062215545,1066941106⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree031
