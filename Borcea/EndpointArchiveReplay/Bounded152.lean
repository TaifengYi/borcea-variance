import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded152

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 402000000000 406289062500 1283088942 1368731971 38 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 402000000000 404144531250 1368731971 1411553485 38 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 402000000000 404144531250 1411553485 1454375000 39 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 404144531250 406289062500 1368731971 1411553485 38 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 404144531250 406289062500 1411553485 1454375000 39 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded152
