import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large076

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 230312500000 231875000000 673076923 721153846 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large076
