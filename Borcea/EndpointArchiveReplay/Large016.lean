import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large016

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140625000000 141250000000 466666667 500000000 30 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large016
