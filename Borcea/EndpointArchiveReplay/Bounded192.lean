import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded192

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 477058593750 478130859375 1638621795 1652644231 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 477058593750 477594726562 1652644231 1659655449 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 477058593750 477594726562 1659655449 1666666667 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 477594726562 478130859375 1652644231 1666666667 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 478130859375 479203125000 1638621795 1652644231 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 478130859375 478666992187 1652644231 1666666667 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 478666992187 479203125000 1652644231 1666666667 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded192
