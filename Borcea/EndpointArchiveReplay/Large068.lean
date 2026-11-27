import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large068

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 228750000000 235000000000 0 384615385 22 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large068
