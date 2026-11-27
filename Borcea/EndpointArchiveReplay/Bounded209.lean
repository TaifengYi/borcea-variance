import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded209

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 504937500000 509226562500 1442307692 1554487179 38 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 509226562500 513515625000 1442307692 1554487179 38 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded209
