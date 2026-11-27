import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded043

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291953125000 292429687500 1033862179 1052764423 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 292429687500 292906250000 1033862179 1052764423 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded043
