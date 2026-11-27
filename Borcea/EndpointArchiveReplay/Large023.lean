import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large023

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 145000000000 150000000000 0 266666667 16 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 145000000000 147500000000 266666667 400000000 27 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 145000000000 146250000000 400000000 466666667 24 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 145000000000 146250000000 466666667 533333334 24 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 146250000000 147500000000 400000000 533333334 24 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 147500000000 150000000000 266666667 400000000 21 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 147500000000 148750000000 400000000 533333334 24 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 148750000000 150000000000 400000000 533333334 24 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large023
