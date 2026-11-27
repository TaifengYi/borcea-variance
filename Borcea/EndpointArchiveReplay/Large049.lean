import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large049

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 220937500000 222500000000 648958333 695312500 33 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 220937500000 221718750000 695312500 718489583 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 220937500000 221328125000 718489583 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 221328125000 221718750000 718489583 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 221718750000 222500000000 695312500 718489583 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 221718750000 222109375000 718489583 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 222109375000 222500000000 718489583 741666667 34 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large049
