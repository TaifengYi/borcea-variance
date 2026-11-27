import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large046

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 218593750000 219375000000 695312500 718489583 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 218593750000 218984375000 718489583 730078125 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 218593750000 218789062500 730078125 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 218789062500 218984375000 730078125 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 218984375000 219375000000 718489583 730078125 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 218984375000 219179687500 730078125 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 219179687500 219375000000 730078125 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large046
