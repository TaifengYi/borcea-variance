import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded082

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 321500000000 322453125000 1034182692 1078341346 37 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 322453125000 323406250000 1034182692 1078341346 37 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded082
