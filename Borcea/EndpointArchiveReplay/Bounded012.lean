import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded012

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291000000000 294812500000 769230769 920448718 36 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 294812500000 298625000000 769230769 920448718 36 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded012
