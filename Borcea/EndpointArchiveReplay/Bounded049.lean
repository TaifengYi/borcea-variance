import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded049

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 292667968750 292906250000 1062215545 1066941106 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 292667968750 292787109375 1066941106 1069303886 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 292667968750 292787109375 1069303886 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 292787109375 292906250000 1066941106 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded049
