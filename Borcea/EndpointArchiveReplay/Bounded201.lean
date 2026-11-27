import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded201

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 487781250000 492070312500 1442307692 1498397435 36 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 487781250000 492070312500 1498397435 1554487179 38 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 492070312500 496359375000 1442307692 1498397435 36 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 492070312500 496359375000 1498397435 1554487179 38 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded201
