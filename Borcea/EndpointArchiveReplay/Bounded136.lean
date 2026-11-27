import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded136

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 358250000000 359812500000 1197307692 1268653846 38 10) (1/400) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 359812500000 361375000000 1197307692 1268653846 38 10) (1/400) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded136
