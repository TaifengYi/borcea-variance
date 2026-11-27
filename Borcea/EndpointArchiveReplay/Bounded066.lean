import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded066

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 298625000000 300531250000 920448718 996057692 36 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 300531250000 302437500000 920448718 996057692 36 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded066
