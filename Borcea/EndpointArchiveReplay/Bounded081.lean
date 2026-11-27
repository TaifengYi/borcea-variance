import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded081

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 321500000000 323406250000 945865384 1034182692 37 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 323406250000 325312500000 945865384 1034182692 37 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded081
