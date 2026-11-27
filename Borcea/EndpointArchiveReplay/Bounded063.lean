import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 296718750000 297671875000 1033862179 1052764423 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 296718750000 297195312500 1052764423 1062215545 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 296718750000 296957031250 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 296957031250 297195312500 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 297195312500 297671875000 1052764423 1062215545 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 297195312500 297433593750 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 297433593750 297671875000 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded063
