import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded059

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 294812500000 295765625000 1033862179 1052764423 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded059
