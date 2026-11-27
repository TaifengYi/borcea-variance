import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large052

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 222500000000 225625000000 564062500 658072917 33 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large052
