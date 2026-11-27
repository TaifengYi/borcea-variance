import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large082

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 235000000000 247500000000 0 384615385 27 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 247500000000 260000000000 0 384615385 27 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large082
