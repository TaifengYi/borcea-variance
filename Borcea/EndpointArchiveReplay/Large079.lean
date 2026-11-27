import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 231875000000 235000000000 576923077 673076923 33 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large079
