import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large020

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 141250000000 141875000000 466666667 500000000 22 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 141250000000 141562500000 500000000 516666667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 141250000000 141406250000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 141250000000 141328125000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 141328125000 141406250000 525000000 533333334 31 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 141406250000 141562500000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 141406250000 141562500000 525000000 533333334 31 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 141562500000 141875000000 500000000 516666667 22 13) (1/1000) false 0 18 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 141562500000 141718750000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l9 : Range (window 141562500000 141718750000 525000000 533333334 31 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l10 : Range (window 141718750000 141875000000 516666667 525000000 31 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l11 : Range (window 141718750000 141875000000 525000000 533333334 31 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large020
