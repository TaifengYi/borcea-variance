import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded069

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 300531250000 302437500000 996057692 1033862179 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 300531250000 301484375000 1033862179 1052764423 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 300531250000 301007812500 1052764423 1071666667 38 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 301007812500 301484375000 1052764423 1071666667 38 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 301484375000 302437500000 1033862179 1052764423 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 301484375000 301960937500 1052764423 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 301960937500 302437500000 1052764423 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded069
