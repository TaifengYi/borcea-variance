import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large005

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 127500000000 130000000000 0 233333333 18 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 127500000000 130000000000 233333333 350000000 23 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 127500000000 128750000000 350000000 408333333 26 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 127500000000 128125000000 408333333 466666667 30 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 128125000000 128750000000 408333333 466666667 30 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 128750000000 130000000000 350000000 408333333 26 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 128750000000 130000000000 408333333 466666667 30 13) (1/1000) false 0 15 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large005
