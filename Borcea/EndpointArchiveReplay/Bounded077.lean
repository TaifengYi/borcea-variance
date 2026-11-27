import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded077

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 313875000000 317687500000 769230769 920448718 35 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 317687500000 321500000000 769230769 920448718 35 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded077
