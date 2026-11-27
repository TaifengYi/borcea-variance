import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded074

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 306250000000 308156250000 920448718 996057692 36 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 308156250000 310062500000 920448718 996057692 36 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded074
