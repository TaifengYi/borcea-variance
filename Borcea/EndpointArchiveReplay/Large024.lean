import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large024

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 150000000000 160000000000 0 266666667 18 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 150000000000 155000000000 266666667 400000000 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 150000000000 152500000000 400000000 533333334 25 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 152500000000 155000000000 400000000 533333334 25 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 155000000000 157500000000 266666667 400000000 20 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 155000000000 157500000000 400000000 533333334 26 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 157500000000 160000000000 266666667 400000000 20 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 157500000000 160000000000 400000000 533333334 26 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large024
