import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded115

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 345804687500 346281250000 1148076923 1160705128 39 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 345804687500 346042968750 1160705128 1167019231 39 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 345804687500 346042968750 1167019231 1173333334 39 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 346042968750 346281250000 1160705128 1173333334 39 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded115
