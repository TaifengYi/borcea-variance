import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded211

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 509226562500 513515625000 1554487179 1610576923 39 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 509226562500 511371093750 1610576923 1638621795 39 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 509226562500 511371093750 1638621795 1666666667 39 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 511371093750 513515625000 1610576923 1638621795 38 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 511371093750 513515625000 1638621795 1666666667 39 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded211
