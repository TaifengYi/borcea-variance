import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large094

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 260000000000 266250000000 384615385 576923077 30 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 260000000000 263125000000 576923077 673076923 31 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 260000000000 261562500000 673076923 769230770 35 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 261562500000 263125000000 673076923 769230770 35 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 263125000000 266250000000 576923077 673076923 31 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 263125000000 264687500000 673076923 769230770 35 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 264687500000 266250000000 673076923 769230770 35 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large094
