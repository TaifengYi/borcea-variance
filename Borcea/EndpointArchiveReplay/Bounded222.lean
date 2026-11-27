import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded222

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 539250000000 543539062500 1442307692 1554487179 37 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 543539062500 547828125000 1442307692 1554487179 37 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 539250000000 543539062500 1554487179 1610576923 38 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 539250000000 543539062500 1610576923 1666666667 40 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 543539062500 547828125000 1554487179 1610576923 38 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 543539062500 547828125000 1610576923 1666666667 39 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded222
