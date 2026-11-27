import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large083

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 235000000000 241250000000 384615385 576923077 31 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large083
