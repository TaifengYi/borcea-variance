import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large032

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 210000000000 213125000000 540625000 630729167 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large032
