import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded104
import Borcea.EndpointArchiveReplay.Bounded105
import Borcea.EndpointArchiveReplay.Bounded106
import Borcea.EndpointArchiveReplay.Bounded107
import Borcea.EndpointArchiveReplay.Bounded108
import Borcea.EndpointArchiveReplay.Bounded109
import Borcea.EndpointArchiveReplay.Bounded110
import Borcea.EndpointArchiveReplay.Bounded111

namespace Borcea.ExteriorReplay.BoundedTree104
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨340562500000,342468750000,958573718,1053245192⟩ :=
  ⟨36,by decide +kernel,Bounded104.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 37) ⟨342468750000,344375000000,958573718,1053245192⟩ :=
  ⟨36,by decide +kernel,Bounded104.l1⟩

def tree : Tree := (.splitK (.leaf 37) (.leaf 37))
def box : Box := ⟨340562500000,344375000000,958573718,1053245192⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree104

namespace Borcea.ExteriorReplay.BoundedTree105
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨340562500000,342468750000,1053245192,1100580929⟩ :=
  ⟨36,by decide +kernel,Bounded105.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨340562500000,341515625000,1100580929,1124248798⟩ :=
  ⟨36,by decide +kernel,Bounded105.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨340562500000,341039062500,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded105.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨341039062500,341515625000,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded105.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨341515625000,342468750000,1100580929,1124248798⟩ :=
  ⟨36,by decide +kernel,Bounded105.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨341515625000,341992187500,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded105.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨341992187500,342468750000,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded105.l6⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))))))
def box : Box := ⟨340562500000,342468750000,1053245192,1147916667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree105

namespace Borcea.ExteriorReplay.BoundedTree106
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨342468750000,344375000000,1053245192,1100580929⟩ :=
  ⟨36,by decide +kernel,Bounded106.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨342468750000,343421875000,1100580929,1124248798⟩ :=
  ⟨36,by decide +kernel,Bounded106.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨342468750000,342945312500,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded106.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨342945312500,343421875000,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded106.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨343421875000,344375000000,1100580929,1124248798⟩ :=
  ⟨36,by decide +kernel,Bounded106.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨343421875000,344375000000,1124248798,1147916667⟩ :=
  ⟨36,by decide +kernel,Bounded106.l5⟩

def tree : Tree := (.splitY (.leaf 38) ((.splitK ((.splitY (.leaf 38) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 38) (.leaf 39))))))
def box : Box := ⟨342468750000,344375000000,1053245192,1147916667⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree106

namespace Borcea.ExteriorReplay.BoundedTree107
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨344375000000,348187500000,769230769,971282051⟩ :=
  ⟨37,by decide +kernel,Bounded107.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 36) ⟨348187500000,352000000000,769230769,971282051⟩ :=
  ⟨37,by decide +kernel,Bounded107.l1⟩

def tree : Tree := (.splitK (.leaf 36) (.leaf 36))
def box : Box := ⟨344375000000,352000000000,769230769,971282051⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree107

namespace Borcea.ExteriorReplay.BoundedTree108
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨344375000000,346281250000,971282051,1072307692⟩ :=
  ⟨36,by decide +kernel,Bounded108.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨346281250000,348187500000,971282051,1072307692⟩ :=
  ⟨37,by decide +kernel,Bounded108.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨344375000000,348187500000,971282051,1072307692⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree108

namespace Borcea.ExteriorReplay.BoundedTree109
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨344375000000,345328125000,1072307692,1122820513⟩ :=
  ⟨36,by decide +kernel,Bounded109.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 38) ⟨345328125000,346281250000,1072307692,1122820513⟩ :=
  ⟨36,by decide +kernel,Bounded109.l1⟩

def tree : Tree := (.splitK (.leaf 38) (.leaf 38))
def box : Box := ⟨344375000000,346281250000,1072307692,1122820513⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree109

namespace Borcea.ExteriorReplay.BoundedTree110
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344375000000,345328125000,1122820513,1148076923⟩ :=
  ⟨36,by decide +kernel,Bounded110.l0⟩

def tree : Tree := .leaf 39
def box : Box := ⟨344375000000,345328125000,1122820513,1148076923⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := l0

end Borcea.ExteriorReplay.BoundedTree110

namespace Borcea.ExteriorReplay.BoundedTree111
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344375000000,344851562500,1148076923,1160705128⟩ :=
  ⟨36,by decide +kernel,Bounded111.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344375000000,344613281250,1160705128,1167019231⟩ :=
  ⟨36,by decide +kernel,Bounded111.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344375000000,344613281250,1167019231,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded111.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344613281250,344851562500,1160705128,1167019231⟩ :=
  ⟨36,by decide +kernel,Bounded111.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) true (.leaf 39) ⟨344613281250,344851562500,1167019231,1173333334⟩ :=
  ⟨36,by decide +kernel,Bounded111.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨344375000000,344851562500,1148076923,1173333334⟩
theorem checked : Certified 12 (11/20) (1/1000) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree111
