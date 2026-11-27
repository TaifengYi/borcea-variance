import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 329125000000 332937500000 769230769 945865384 36 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 332937500000 336750000000 769230769 945865384 35 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded091
