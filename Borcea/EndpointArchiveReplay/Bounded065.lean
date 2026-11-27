import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded065

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 298625000000 302437500000 769230769 920448718 36 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 302437500000 306250000000 769230769 920448718 36 12) (1/1000) true 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded065
