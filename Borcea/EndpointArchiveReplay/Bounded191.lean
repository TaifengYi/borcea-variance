import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded191

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 477058593750 478130859375 1610576923 1638621795 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 478130859375 479203125000 1610576923 1638621795 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded191
