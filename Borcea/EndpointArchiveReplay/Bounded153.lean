import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded153

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 406289062500 410578125000 1283088942 1368731971 38 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 406289062500 408433593750 1368731971 1411553485 38 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 406289062500 408433593750 1411553485 1454375000 39 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 408433593750 410578125000 1368731971 1411553485 38 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 408433593750 410578125000 1411553485 1454375000 39 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded153
