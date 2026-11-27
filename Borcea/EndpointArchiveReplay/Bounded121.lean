import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded121

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 348187500000 349140625000 1122820513 1148076923 38 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 348187500000 348664062500 1148076923 1160705128 38 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 348187500000 348664062500 1160705128 1173333334 39 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 348664062500 349140625000 1148076923 1160705128 38 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 348664062500 349140625000 1160705128 1173333334 39 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded121
