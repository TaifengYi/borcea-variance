import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded223

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 547828125000 556406250000 1442307692 1554487179 39 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 547828125000 552117187500 1554487179 1610576923 38 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 547828125000 552117187500 1610576923 1666666667 39 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 552117187500 556406250000 1554487179 1610576923 38 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 552117187500 556406250000 1610576923 1666666667 39 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded223
