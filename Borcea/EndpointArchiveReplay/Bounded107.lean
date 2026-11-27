import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded107

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 344375000000 348187500000 769230769 971282051 36 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 348187500000 352000000000 769230769 971282051 36 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded107
