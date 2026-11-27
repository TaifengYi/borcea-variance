import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded051

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 292906250000 293382812500 1033862179 1052764423 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 293382812500 293859375000 1033862179 1052764423 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded051
