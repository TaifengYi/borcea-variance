import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded032

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291238281250 291297851562 1066941106 1069303886 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291297851562 291357421875 1066941106 1069303886 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded032
