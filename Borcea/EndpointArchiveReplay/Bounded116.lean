import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded116

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 346281250000 347234375000 1072307692 1122820513 38 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 347234375000 348187500000 1072307692 1122820513 38 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded116
