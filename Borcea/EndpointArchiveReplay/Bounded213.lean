import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded213

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 513515625000 517804687500 1554487179 1610576923 39 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 513515625000 515660156250 1610576923 1638621795 38 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 513515625000 515660156250 1638621795 1666666667 39 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 515660156250 517804687500 1610576923 1666666667 40 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 517804687500 522093750000 1554487179 1610576923 39 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 517804687500 519949218750 1610576923 1666666667 39 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 519949218750 522093750000 1610576923 1666666667 39 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded213
