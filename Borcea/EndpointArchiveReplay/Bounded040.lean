import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded040

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291714843750 291953125000 1062215545 1066941106 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded040
