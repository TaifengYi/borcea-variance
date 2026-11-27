import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large025

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 160000000000 170000000000 0 300000000 20 13) (1/1000) false 0 20 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 160000000000 165000000000 300000000 450000000 25 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 160000000000 162500000000 450000000 525000000 26 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 160000000000 161250000000 525000000 600000000 27 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 161250000000 162500000000 525000000 600000000 27 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 162500000000 165000000000 450000000 525000000 26 13) (1/1000) false 0 19 :=
  (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 162500000000 165000000000 525000000 600000000 28 13) (1/1000) false 0 20 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 165000000000 170000000000 300000000 450000000 24 13) (1/1000) false 0 20 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 165000000000 167500000000 450000000 600000000 28 13) (1/1000) false 0 20 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 167500000000 170000000000 450000000 600000000 29 13) (1/1000) false 0 20 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large025
