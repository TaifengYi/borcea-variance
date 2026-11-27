import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large060

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 225625000000 227187500000 667187500 714843750 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large060
