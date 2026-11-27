import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded027

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291119140625 291178710937 1066941106 1069303886 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291178710937 291238281250 1066941106 1069303886 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded027
