import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large096

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 272500000000 278750000000 384615385 576923077 29 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 272500000000 275625000000 576923077 673076923 31 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 272500000000 275625000000 673076923 769230770 35 15) (1/1000) false 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 275625000000 278750000000 576923077 673076923 30 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 275625000000 278750000000 673076923 769230770 35 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 278750000000 285000000000 384615385 576923077 29 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 278750000000 281875000000 576923077 673076923 30 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 278750000000 281875000000 673076923 769230770 35 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 281875000000 285000000000 576923077 673076923 30 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 281875000000 285000000000 673076923 769230770 35 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large096
