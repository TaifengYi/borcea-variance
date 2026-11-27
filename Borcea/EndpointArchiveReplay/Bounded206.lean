import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded206

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 496359375000 498503906250 1554487179 1610576923 38 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 498503906250 500648437500 1554487179 1610576923 38 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 496359375000 498503906250 1610576923 1638621795 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 496359375000 497431640625 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 497431640625 498503906250 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 498503906250 500648437500 1610576923 1638621795 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 498503906250 499576171875 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l7 : Range (window 499576171875 500648437500 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded206
