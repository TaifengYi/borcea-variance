import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded096
import Borcea.EndpointArchiveReplay.Bounded097
import Borcea.EndpointArchiveReplay.Bounded098
import Borcea.EndpointArchiveReplay.Bounded099
import Borcea.EndpointArchiveReplay.Bounded100
import Borcea.EndpointArchiveReplay.Bounded101
import Borcea.EndpointArchiveReplay.Bounded102
import Borcea.EndpointArchiveReplay.Bounded103

namespace Borcea.ExteriorReplay.BoundedTree096
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨332937500000,334843750000,1034182692,1078341346⟩ :=
  ⟨35,by decide +kernel,Bounded096.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨332937500000,333890625000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded096.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨332937500000,333890625000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded096.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨333890625000,334843750000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded096.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨333890625000,334843750000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded096.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))))
def box : Box := ⟨332937500000,334843750000,1034182692,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree096

namespace Borcea.ExteriorReplay.BoundedTree097
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨334843750000,336750000000,1034182692,1078341346⟩ :=
  ⟨36,by decide +kernel,Bounded097.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨334843750000,335796875000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded097.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨334843750000,335796875000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded097.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨335796875000,336750000000,1078341346,1100420673⟩ :=
  ⟨35,by decide +kernel,Bounded097.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨335796875000,336750000000,1100420673,1122500000⟩ :=
  ⟨35,by decide +kernel,Bounded097.l4⟩

def tree : Tree := (.splitY (.leaf 37) ((.splitK ((.splitY (.leaf 37) (.leaf 38))) ((.splitY (.leaf 37) (.leaf 38))))))
def box : Box := ⟨334843750000,336750000000,1034182692,1122500000⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree097

namespace Borcea.ExteriorReplay.BoundedTree098
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨336750000000,340562500000,769230769,958573718⟩ :=
  ⟨36,by decide +kernel,Bounded098.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨340562500000,344375000000,769230769,958573718⟩ :=
  ⟨37,by decide +kernel,Bounded098.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨336750000000,344375000000,769230769,958573718⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree098

namespace Borcea.ExteriorReplay.BoundedTree099
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨336750000000,338656250000,958573718,1053245192⟩ :=
  ⟨36,by decide +kernel,Bounded099.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨338656250000,340562500000,958573718,1053245192⟩ :=
  ⟨36,by decide +kernel,Bounded099.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨336750000000,340562500000,958573718,1053245192⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree099

namespace Borcea.ExteriorReplay.BoundedTree100
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨336750000000,338656250000,1053245192,1100580929⟩ :=
  ⟨36,by decide +kernel,Bounded100.l0⟩

def tree : Tree := .leaf 38
def box : Box := ⟨336750000000,338656250000,1053245192,1100580929⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree100

namespace Borcea.ExteriorReplay.BoundedTree101
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨336750000000,337703125000,1100580929,1124248798⟩ :=
  ⟨35,by decide +kernel,Bounded101.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨336750000000,337226562500,1124248798,1136082732⟩ :=
  ⟨35,by decide +kernel,Bounded101.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨336750000000,337226562500,1136082732,1147916667⟩ :=
  ⟨35,by decide +kernel,Bounded101.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨337226562500,337703125000,1124248798,1136082732⟩ :=
  ⟨35,by decide +kernel,Bounded101.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨337226562500,337703125000,1136082732,1147916667⟩ :=
  ⟨35,by decide +kernel,Bounded101.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 38))) ((.splitY (.leaf 38) (.leaf 38))))))
def box : Box := ⟨336750000000,337703125000,1100580929,1147916667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree101

namespace Borcea.ExteriorReplay.BoundedTree102
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨337703125000,338656250000,1100580929,1124248798⟩ :=
  ⟨36,by decide +kernel,Bounded102.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨337703125000,338179687500,1124248798,1136082732⟩ :=
  ⟨36,by decide +kernel,Bounded102.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨337703125000,338179687500,1136082732,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded102.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨338179687500,338656250000,1124248798,1136082732⟩ :=
  ⟨36,by decide +kernel,Bounded102.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨338179687500,338656250000,1136082732,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded102.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 38))) ((.splitY (.leaf 38) (.leaf 38))))))
def box : Box := ⟨337703125000,338656250000,1100580929,1147916667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree102

namespace Borcea.ExteriorReplay.BoundedTree103
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨338656250000,340562500000,1053245192,1100580929⟩ :=
  ⟨36,by decide +kernel,Bounded103.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨338656250000,339609375000,1100580929,1124248798⟩ :=
  ⟨36,by decide +kernel,Bounded103.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨338656250000,339132812500,1124248798,1147916667⟩ :=
  ⟨35,by decide +kernel,Bounded103.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨339132812500,339609375000,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded103.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨339609375000,340562500000,1100580929,1124248798⟩ :=
  ⟨36,by decide +kernel,Bounded103.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨339609375000,340085937500,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded103.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨340085937500,340562500000,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded103.l6⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 38))))) ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))))))
def box : Box := ⟨338656250000,340562500000,1053245192,1147916667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree103
