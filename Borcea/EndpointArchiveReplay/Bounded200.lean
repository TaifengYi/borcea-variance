import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 487781250000 496359375000 1217948718 1330128205 34 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 487781250000 496359375000 1330128205 1442307692 38 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 496359375000 504937500000 1217948718 1330128205 34 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 496359375000 504937500000 1330128205 1442307692 37 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded200
