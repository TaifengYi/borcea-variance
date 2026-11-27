import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded092

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 329125000000 331031250000 945865384 1034182692 37 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 331031250000 332937500000 945865384 1034182692 36 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded092
