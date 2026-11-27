import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded229

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 625031250000 633609375000 1442307692 1554487179 37 9) (17/2500) true 0 62 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=46) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 625031250000 633609375000 1554487179 1666666667 40 9) (17/2500) true 0 61 :=
  (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 633609375000 642187500000 1442307692 1554487179 37 9) (17/2500) true 0 62 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=46) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 633609375000 642187500000 1554487179 1666666667 40 9) (17/2500) true 0 62 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=46) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded229
