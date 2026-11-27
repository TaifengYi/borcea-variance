import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large007

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 135000000000 140000000000 0 233333333 23 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 135000000000 137500000000 233333333 350000000 23 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 135000000000 136250000000 350000000 466666667 30 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 136250000000 137500000000 350000000 466666667 30 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 137500000000 140000000000 233333333 350000000 24 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 137500000000 138750000000 350000000 466666667 30 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 138750000000 140000000000 350000000 466666667 22 13) (1/1000) false 0 17 :=
  (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large007
