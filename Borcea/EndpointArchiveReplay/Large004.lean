import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large004

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 125000000000 127500000000 0 233333333 16 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 125000000000 127500000000 233333333 350000000 24 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 125000000000 126250000000 350000000 408333333 27 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 125000000000 125625000000 408333333 466666667 29 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 125625000000 126250000000 408333333 466666667 29 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 126250000000 127500000000 350000000 408333333 27 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 126250000000 127500000000 408333333 466666667 30 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large004
