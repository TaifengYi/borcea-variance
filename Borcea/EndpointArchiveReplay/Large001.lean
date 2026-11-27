import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large001

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 120625000000 121250000000 0 233333333 14 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 120625000000 121250000000 233333333 350000000 23 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 120625000000 121250000000 350000000 408333333 25 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 120625000000 121250000000 408333333 437500000 26 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 120625000000 121250000000 437500000 466666667 27 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large001
