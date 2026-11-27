import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large012

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140000000000 140312500000 500000000 516666667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large012
