import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291119140625 291178710937 1069303886 1070485276 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded028
