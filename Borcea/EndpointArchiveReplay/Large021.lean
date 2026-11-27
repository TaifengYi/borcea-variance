import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large021

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 141875000000 142500000000 466666667 500000000 22 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 141875000000 142187500000 500000000 516666667 22 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 141875000000 142031250000 516666667 525000000 31 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 141875000000 142031250000 525000000 533333334 31 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 142031250000 142187500000 516666667 533333334 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 142187500000 142500000000 500000000 516666667 22 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 142187500000 142500000000 516666667 533333334 23 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large021
