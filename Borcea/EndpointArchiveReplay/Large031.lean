import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large031

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 210000000000 216250000000 360416667 540625000 31 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large031
