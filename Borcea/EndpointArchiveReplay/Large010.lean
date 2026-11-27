import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140000000000 141250000000 400000000 466666667 21 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large010
