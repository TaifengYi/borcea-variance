import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large008

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140000000000 145000000000 0 266666667 26 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large008
