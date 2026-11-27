import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded204

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 492070312500 494214843750 1554487179 1610576923 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 494214843750 496359375000 1554487179 1610576923 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 492070312500 494214843750 1610576923 1638621795 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 492070312500 493142578125 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 493142578125 494214843750 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 494214843750 496359375000 1610576923 1638621795 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 494214843750 495287109375 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l7 : Range (window 495287109375 496359375000 1638621795 1666666667 39 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded204
