import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded076

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 310062500000 313875000000 920448718 996057692 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 310062500000 311968750000 996057692 1033862179 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 310062500000 311015625000 1033862179 1071666667 38 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 311015625000 311968750000 1033862179 1071666667 38 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 311968750000 313875000000 996057692 1033862179 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 311968750000 312921875000 1033862179 1071666667 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 312921875000 313875000000 1033862179 1071666667 37 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded076
