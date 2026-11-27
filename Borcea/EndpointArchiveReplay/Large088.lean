import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large088

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 241250000000 247500000000 384615385 576923077 31 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large088
