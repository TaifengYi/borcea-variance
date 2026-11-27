import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large014

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140156250000 140312500000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 140156250000 140234375000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 140156250000 140195312500 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 140195312500 140234375000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 140234375000 140312500000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 140234375000 140312500000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large014
