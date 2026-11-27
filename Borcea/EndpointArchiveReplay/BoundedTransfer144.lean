import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded144
import Borcea.EndpointArchiveReplay.Bounded145
import Borcea.EndpointArchiveReplay.Bounded146
import Borcea.EndpointArchiveReplay.Bounded147
import Borcea.EndpointArchiveReplay.Bounded148
import Borcea.EndpointArchiveReplay.Bounded149
import Borcea.EndpointArchiveReplay.Bounded150
import Borcea.EndpointArchiveReplay.Bounded151

namespace Borcea.ExteriorReplay.BoundedTree144
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨373875000000,377000000000,1197307692,1268653846⟩ :=
  ⟨39,by decide +kernel,Bounded144.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨373875000000,375437500000,1268653846,1304326923⟩ :=
  ⟨38,by decide +kernel,Bounded144.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨373875000000,375437500000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded144.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨375437500000,377000000000,1268653846,1304326923⟩ :=
  ⟨39,by decide +kernel,Bounded144.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨375437500000,377000000000,1304326923,1340000000⟩ :=
  ⟨38,by decide +kernel,Bounded144.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨373875000000,377000000000,1197307692,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree144

namespace Borcea.ExteriorReplay.BoundedTree145
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨377000000000,380125000000,1054615384,1197307692⟩ :=
  ⟨39,by decide +kernel,Bounded145.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨380125000000,383250000000,1054615384,1197307692⟩ :=
  ⟨40,by decide +kernel,Bounded145.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨377000000000,383250000000,1054615384,1197307692⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree145

namespace Borcea.ExteriorReplay.BoundedTree146
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨377000000000,380125000000,1197307692,1268653846⟩ :=
  ⟨39,by decide +kernel,Bounded146.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨377000000000,378562500000,1268653846,1304326923⟩ :=
  ⟨39,by decide +kernel,Bounded146.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨377000000000,378562500000,1304326923,1340000000⟩ :=
  ⟨39,by decide +kernel,Bounded146.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨378562500000,380125000000,1268653846,1304326923⟩ :=
  ⟨39,by decide +kernel,Bounded146.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨378562500000,380125000000,1304326923,1340000000⟩ :=
  ⟨39,by decide +kernel,Bounded146.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨380125000000,383250000000,1197307692,1268653846⟩ :=
  ⟨39,by decide +kernel,Bounded146.l5⟩

private theorem l6 : Certified 10 (11/20) (1/400) true (.leaf 40) ⟨380125000000,381687500000,1268653846,1340000000⟩ :=
  ⟨39,by decide +kernel,Bounded146.l6⟩

private theorem l7 : Certified 10 (11/20) (1/400) true (.leaf 40) ⟨381687500000,383250000000,1268653846,1340000000⟩ :=
  ⟨39,by decide +kernel,Bounded146.l7⟩

def tree : Tree := (.splitK ((.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))))) ((.splitY (.leaf 38) ((.splitK (.leaf 40) (.leaf 40))))))
def box : Box := ⟨377000000000,383250000000,1197307692,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree146

namespace Borcea.ExteriorReplay.BoundedTree147
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨383250000000,389500000000,1054615384,1197307692⟩ :=
  ⟨40,by decide +kernel,Bounded147.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨383250000000,386375000000,1197307692,1268653846⟩ :=
  ⟨40,by decide +kernel,Bounded147.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 40) ⟨383250000000,384812500000,1268653846,1340000000⟩ :=
  ⟨39,by decide +kernel,Bounded147.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨384812500000,386375000000,1268653846,1340000000⟩ :=
  ⟨39,by decide +kernel,Bounded147.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨386375000000,389500000000,1197307692,1268653846⟩ :=
  ⟨40,by decide +kernel,Bounded147.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨386375000000,387937500000,1268653846,1340000000⟩ :=
  ⟨40,by decide +kernel,Bounded147.l5⟩

private theorem l6 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨387937500000,389500000000,1268653846,1340000000⟩ :=
  ⟨40,by decide +kernel,Bounded147.l6⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 40) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨383250000000,389500000000,1054615384,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree147

namespace Borcea.ExteriorReplay.BoundedTree148
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨389500000000,395750000000,1054615384,1197307692⟩ :=
  ⟨41,by decide +kernel,Bounded148.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨389500000000,392625000000,1197307692,1268653846⟩ :=
  ⟨40,by decide +kernel,Bounded148.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨389500000000,391062500000,1268653846,1340000000⟩ :=
  ⟨40,by decide +kernel,Bounded148.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨391062500000,392625000000,1268653846,1340000000⟩ :=
  ⟨40,by decide +kernel,Bounded148.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨392625000000,395750000000,1197307692,1268653846⟩ :=
  ⟨40,by decide +kernel,Bounded148.l4⟩

private theorem l5 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨392625000000,394187500000,1268653846,1340000000⟩ :=
  ⟨40,by decide +kernel,Bounded148.l5⟩

private theorem l6 : Certified 10 (11/20) (1/400) true (.leaf 39) ⟨394187500000,395750000000,1268653846,1340000000⟩ :=
  ⟨40,by decide +kernel,Bounded148.l6⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 38) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨389500000000,395750000000,1054615384,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree148

namespace Borcea.ExteriorReplay.BoundedTree149
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨395750000000,402000000000,1054615384,1197307692⟩ :=
  ⟨41,by decide +kernel,Bounded149.l0⟩

private theorem l1 : Certified 10 (11/20) (1/400) true (.leaf 38) ⟨395750000000,398875000000,1197307692,1268653846⟩ :=
  ⟨41,by decide +kernel,Bounded149.l1⟩

private theorem l2 : Certified 10 (11/20) (1/400) true (.leaf 40) ⟨395750000000,398875000000,1268653846,1340000000⟩ :=
  ⟨40,by decide +kernel,Bounded149.l2⟩

private theorem l3 : Certified 10 (11/20) (1/400) true (.leaf 37) ⟨398875000000,402000000000,1197307692,1268653846⟩ :=
  ⟨41,by decide +kernel,Bounded149.l3⟩

private theorem l4 : Certified 10 (11/20) (1/400) true (.leaf 40) ⟨398875000000,402000000000,1268653846,1340000000⟩ :=
  ⟨41,by decide +kernel,Bounded149.l4⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) (.leaf 40))) ((.splitY (.leaf 37) (.leaf 40))))))
def box : Box := ⟨395750000000,402000000000,1054615384,1340000000⟩
theorem checked : Certified 10 (11/20) (1/400) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree149

namespace Borcea.ExteriorReplay.BoundedTree150
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨402000000000,410578125000,769230769,940516826⟩ :=
  ⟨42,by decide +kernel,Bounded150.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨402000000000,410578125000,940516826,1111802884⟩ :=
  ⟨42,by decide +kernel,Bounded150.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨410578125000,419156250000,769230769,940516826⟩ :=
  ⟨42,by decide +kernel,Bounded150.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨410578125000,419156250000,940516826,1111802884⟩ :=
  ⟨42,by decide +kernel,Bounded150.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 35) (.leaf 35))) ((.splitY (.leaf 36) (.leaf 37))))
def box : Box := ⟨402000000000,419156250000,769230769,1111802884⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree150

namespace Borcea.ExteriorReplay.BoundedTree151
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨402000000000,406289062500,1111802884,1283088942⟩ :=
  ⟨41,by decide +kernel,Bounded151.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨406289062500,410578125000,1111802884,1283088942⟩ :=
  ⟨42,by decide +kernel,Bounded151.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨402000000000,410578125000,1111802884,1283088942⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree151
