import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large015

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 140312500000 140625000000 500000000 516666667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l1 : Range (window 140312500000 140468750000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l2 : Range (window 140312500000 140390625000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l3 : Range (window 140312500000 140390625000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l4 : Range (window 140390625000 140468750000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l5 : Range (window 140390625000 140468750000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l6 : Range (window 140468750000 140625000000 516666667 525000000 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l7 : Range (window 140468750000 140546875000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l8 : Range (window 140468750000 140546875000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l9 : Range (window 140546875000 140625000000 525000000 529166667 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

theorem l10 : Range (window 140546875000 140625000000 529166667 533333334 31 13) (1/1000) false 0 16 :=
  (fromList (by decide +kernel))

end Borcea.ExteriorReplay.Large015
