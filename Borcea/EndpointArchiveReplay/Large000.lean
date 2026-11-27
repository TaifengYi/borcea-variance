import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large000

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 120000000000 120312500000 0 233333333 13 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 120000000000 120312500000 233333333 350000000 22 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 120000000000 120312500000 350000000 408333333 24 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 120000000000 120312500000 408333333 437500000 28 13) (1/1000) false 0 14 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 120000000000 120312500000 437500000 466666667 30 13) (1/1000) false 0 14 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 120312500000 120625000000 0 233333333 13 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 120312500000 120625000000 233333333 350000000 22 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l7 : Range (window 120312500000 120625000000 350000000 408333333 25 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l8 : Range (window 120312500000 120625000000 408333333 437500000 26 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l9 : Range (window 120312500000 120625000000 437500000 466666667 30 13) (1/1000) false 0 14 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large000
