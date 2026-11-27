import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large018

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140937500000 141250000000 500000000 516666667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 140937500000 141093750000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 140937500000 141015625000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 141015625000 141093750000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 141093750000 141250000000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 141093750000 141171875000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 141171875000 141250000000 525000000 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large018
