import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large102

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 360000000000 385000000000 0 384615385 25 15) (1/1000) false 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 385000000000 410000000000 0 384615385 22 15) (1/1000) false 0 45 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large102
