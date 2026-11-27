import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large065

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 227187500000 228750000000 667187500 714843750 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large065
