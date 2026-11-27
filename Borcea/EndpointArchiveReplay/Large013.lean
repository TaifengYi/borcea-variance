import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large013

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140000000000 140156250000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 140000000000 140078125000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 140000000000 140039062500 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 140039062500 140078125000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 140078125000 140156250000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 140078125000 140117187500 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 140117187500 140156250000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large013
