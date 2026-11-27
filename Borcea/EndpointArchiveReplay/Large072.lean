import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large072

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 228750000000 229531250000 721153846 745192308 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large072
