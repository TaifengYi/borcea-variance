import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large009

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140000000000 142500000000 266666667 400000000 24 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large009
