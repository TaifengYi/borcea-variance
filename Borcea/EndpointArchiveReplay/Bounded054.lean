import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded054

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 293859375000 294335937500 1033862179 1052764423 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 294335937500 294812500000 1033862179 1052764423 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded054
