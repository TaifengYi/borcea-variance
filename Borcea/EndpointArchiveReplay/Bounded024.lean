import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded024

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291059570312 291089355468 1069303886 1070485276 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291089355468 291119140625 1069303886 1070485276 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded024
