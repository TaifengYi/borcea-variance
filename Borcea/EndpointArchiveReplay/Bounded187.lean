import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded187

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 474914062500 477058593750 1554487179 1582532051 38 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 474914062500 477058593750 1582532051 1610576923 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 477058593750 479203125000 1554487179 1582532051 38 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 477058593750 479203125000 1582532051 1610576923 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded187
