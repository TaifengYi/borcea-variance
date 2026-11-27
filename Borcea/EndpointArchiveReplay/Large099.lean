import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large099

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 310000000000 322500000000 0 384615385 23 15) (1/1000) false 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 322500000000 335000000000 0 384615385 22 15) (1/1000) false 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 335000000000 360000000000 0 384615385 23 15) (1/1000) false 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large099
