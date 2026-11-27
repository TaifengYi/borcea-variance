import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large040

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 216250000000 217031250000 695312500 718489583 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large040
