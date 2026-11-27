import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded135

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 358250000000 361375000000 1054615384 1197307692 38 10) (1/400) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 361375000000 364500000000 1054615384 1197307692 38 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded135
