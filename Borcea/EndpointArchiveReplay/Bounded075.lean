import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded075

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 306250000000 308156250000 996057692 1033862179 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 306250000000 307203125000 1033862179 1052764423 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 306250000000 307203125000 1052764423 1071666667 38 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 307203125000 308156250000 1033862179 1052764423 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 307203125000 308156250000 1052764423 1071666667 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 308156250000 310062500000 996057692 1033862179 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 308156250000 309109375000 1033862179 1071666667 38 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l7 : Range (window 309109375000 310062500000 1033862179 1071666667 38 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded075
