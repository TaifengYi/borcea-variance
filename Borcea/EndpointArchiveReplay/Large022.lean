import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large022

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 142500000000 145000000000 266666667 400000000 25 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 142500000000 143750000000 400000000 466666667 22 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 142500000000 143125000000 466666667 500000000 22 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 142500000000 142812500000 500000000 533333334 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 142812500000 143125000000 500000000 533333334 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 143125000000 143750000000 466666667 500000000 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 143125000000 143750000000 500000000 533333334 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 143750000000 145000000000 400000000 466666667 24 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 143750000000 144375000000 466666667 533333334 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 144375000000 145000000000 466666667 533333334 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large022
