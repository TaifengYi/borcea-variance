import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large050

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 222500000000 225625000000 0 376041667 20 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large050
