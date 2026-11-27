import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded155

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 410578125000 414867187500 1283088942 1368731971 38 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 410578125000 412722656250 1368731971 1411553485 38 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 410578125000 412722656250 1411553485 1454375000 39 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 412722656250 414867187500 1368731971 1454375000 40 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 414867187500 419156250000 1283088942 1368731971 38 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 414867187500 417011718750 1368731971 1454375000 40 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 417011718750 419156250000 1368731971 1454375000 39 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded155
