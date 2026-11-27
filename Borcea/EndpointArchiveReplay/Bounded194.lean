import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded194

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 479203125000 481347656250 1554487179 1582532051 38 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 479203125000 481347656250 1582532051 1610576923 39 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 481347656250 483492187500 1554487179 1610576923 39 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded194
