import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded224

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 556406250000 564984375000 1442307692 1554487179 39 9) (17/2500) true 0 55 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 556406250000 560695312500 1554487179 1610576923 38 9) (17/2500) true 0 55 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 556406250000 560695312500 1610576923 1666666667 39 9) (17/2500) true 0 55 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 560695312500 564984375000 1554487179 1610576923 38 9) (17/2500) true 0 55 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 560695312500 564984375000 1610576923 1666666667 39 9) (17/2500) true 0 55 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded224
