import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded003

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 260500000000 264312500000 769230769 869615384 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded003
