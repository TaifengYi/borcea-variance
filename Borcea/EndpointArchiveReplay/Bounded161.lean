import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded161

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 436312500000 438457031250 1368870192 1468810096 40 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 438457031250 440601562500 1368870192 1468810096 40 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded161
