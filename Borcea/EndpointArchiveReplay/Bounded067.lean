import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded067

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 298625000000 300531250000 996057692 1033862179 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded067
