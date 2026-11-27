import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded080

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 321500000000 325312500000 769230769 945865384 36 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 325312500000 329125000000 769230769 945865384 36 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded080
