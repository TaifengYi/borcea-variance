import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded151

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 402000000000 406289062500 1111802884 1283088942 37 9) (17/2500) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 406289062500 410578125000 1111802884 1283088942 37 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded151
