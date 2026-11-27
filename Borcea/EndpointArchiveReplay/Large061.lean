import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large061

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 225625000000 226406250000 714843750 738671875 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large061
