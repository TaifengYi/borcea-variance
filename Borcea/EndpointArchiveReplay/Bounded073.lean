import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded073

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 306250000000 310062500000 769230769 920448718 35 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 310062500000 313875000000 769230769 920448718 35 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded073
