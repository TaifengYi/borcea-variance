import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large036

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 216250000000 222500000000 0 370833333 22 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large036
