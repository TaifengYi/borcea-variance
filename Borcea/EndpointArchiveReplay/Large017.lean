import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large017

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140625000000 140937500000 500000000 516666667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 140625000000 140781250000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 140625000000 140703125000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 140625000000 140703125000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 140703125000 140781250000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 140781250000 140937500000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 140781250000 140859375000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l7 : Range (window 140859375000 140937500000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large017
