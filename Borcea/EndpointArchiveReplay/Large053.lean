import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large053

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 222500000000 224062500000 658072917 705078125 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large053
