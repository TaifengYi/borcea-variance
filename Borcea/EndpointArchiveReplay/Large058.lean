import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large058

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 225625000000 228750000000 381250000 571875000 29 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large058
