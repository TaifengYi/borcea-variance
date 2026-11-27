import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded016
import Borcea.EndpointArchiveReplay.Bounded017
import Borcea.EndpointArchiveReplay.Bounded018
import Borcea.EndpointArchiveReplay.Bounded019
import Borcea.EndpointArchiveReplay.Bounded020
import Borcea.EndpointArchiveReplay.Bounded021
import Borcea.EndpointArchiveReplay.Bounded022
import Borcea.EndpointArchiveReplay.Bounded023

namespace Borcea.ExteriorReplay.BoundedTree016
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291238281250,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded016.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291238281250,291476562500,1052764423,1062215545⟩ :=
  ⟨31,by decide +kernel,Bounded016.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,291476562500,1052764423,1062215545⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree016

namespace Borcea.ExteriorReplay.BoundedTree017
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291119140625,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded017.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291119140625,291238281250,1062215545,1066941106⟩ :=
  ⟨31,by decide +kernel,Bounded017.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,291238281250,1062215545,1066941106⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree017

namespace Borcea.ExteriorReplay.BoundedTree018
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291059570312,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded018.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291059570312,291119140625,1066941106,1069303886⟩ :=
  ⟨31,by decide +kernel,Bounded018.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,291119140625,1066941106,1069303886⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree018

namespace Borcea.ExteriorReplay.BoundedTree019
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291029785156,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded019.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291029785156,291059570312,1069303886,1070485276⟩ :=
  ⟨31,by decide +kernel,Bounded019.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,291059570312,1069303886,1070485276⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree019

namespace Borcea.ExteriorReplay.BoundedTree020
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291014892578,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded020.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291014892578,291029785156,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded020.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨291000000000,291029785156,1070485276,1071075971⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree020

namespace Borcea.ExteriorReplay.BoundedTree021
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291014892578,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded021.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291007446289,1071371319,1071518993⟩ :=
  ⟨31,by decide +kernel,Bounded021.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291000000000,291007446289,1071518993,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded021.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291007446289,291014892578,1071371319,1071518993⟩ :=
  ⟨31,by decide +kernel,Bounded021.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291007446289,291014892578,1071518993,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded021.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291000000000,291014892578,1071075971,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree021

namespace Borcea.ExteriorReplay.BoundedTree022
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291014892578,291029785156,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded022.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291014892578,291022338867,1071371319,1071518993⟩ :=
  ⟨31,by decide +kernel,Bounded022.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291014892578,291022338867,1071518993,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded022.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291022338867,291029785156,1071371319,1071518993⟩ :=
  ⟨31,by decide +kernel,Bounded022.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291022338867,291029785156,1071518993,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded022.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 37))) ((.splitY (.leaf 37) (.leaf 37))))))
def box : Box := ⟨291014892578,291029785156,1071075971,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree022

namespace Borcea.ExteriorReplay.BoundedTree023
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291029785156,291059570312,1070485276,1071075971⟩ :=
  ⟨31,by decide +kernel,Bounded023.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291029785156,291044677734,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded023.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291029785156,291037231445,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded023.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291037231445,291044677734,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded023.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291044677734,291059570312,1071075971,1071371319⟩ :=
  ⟨31,by decide +kernel,Bounded023.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291044677734,291052124023,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded023.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨291052124023,291059570312,1071371319,1071666667⟩ :=
  ⟨31,by decide +kernel,Bounded023.l6⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))) ((.splitY (.leaf 37) ((.splitK (.leaf 37) (.leaf 37))))))))
def box : Box := ⟨291029785156,291059570312,1070485276,1071666667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree023
