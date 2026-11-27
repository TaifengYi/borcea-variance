import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded031

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291238281250 291357421875 1062215545 1066941106 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291357421875 291476562500 1062215545 1066941106 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded031
