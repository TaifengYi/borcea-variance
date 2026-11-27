import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded061

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 295765625000 296718750000 1033862179 1052764423 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 295765625000 296242187500 1052764423 1062215545 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 295765625000 296003906250 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 296003906250 296242187500 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 296242187500 296718750000 1052764423 1062215545 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 296242187500 296480468750 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 296480468750 296718750000 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded061
