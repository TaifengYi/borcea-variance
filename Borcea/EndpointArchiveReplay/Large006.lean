import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large006

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 130000000000 132500000000 0 233333333 19 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 130000000000 132500000000 233333333 350000000 24 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 130000000000 131250000000 350000000 408333333 25 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 130000000000 131250000000 408333333 466666667 27 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 131250000000 132500000000 350000000 408333333 25 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 131250000000 132500000000 408333333 466666667 28 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 132500000000 135000000000 0 233333333 20 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l7 : Range (window 132500000000 135000000000 233333333 350000000 24 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l8 : Range (window 132500000000 133750000000 350000000 466666667 29 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l9 : Range (window 133750000000 135000000000 350000000 466666667 29 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large006
