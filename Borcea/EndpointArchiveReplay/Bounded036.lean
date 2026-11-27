import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded036

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291476562500 291714843750 1052764423 1062215545 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291714843750 291953125000 1052764423 1062215545 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded036
