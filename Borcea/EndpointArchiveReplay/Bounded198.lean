import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded198

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 483492187500 485636718750 1610576923 1638621795 39 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 483492187500 484564453125 1638621795 1652644231 39 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 483492187500 484564453125 1652644231 1666666667 39 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 484564453125 485636718750 1638621795 1652644231 39 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 484564453125 485636718750 1652644231 1666666667 39 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded198
