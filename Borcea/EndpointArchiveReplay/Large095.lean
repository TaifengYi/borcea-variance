import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large095

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 266250000000 272500000000 384615385 576923077 29 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 266250000000 269375000000 576923077 673076923 31 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 266250000000 267812500000 673076923 769230770 35 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 267812500000 269375000000 673076923 769230770 35 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 269375000000 272500000000 576923077 673076923 31 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 269375000000 270937500000 673076923 769230770 34 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 270937500000 272500000000 673076923 769230770 34 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large095
