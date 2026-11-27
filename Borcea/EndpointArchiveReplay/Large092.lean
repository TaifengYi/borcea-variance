import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large092

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 253750000000 260000000000 384615385 576923077 30 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 253750000000 256875000000 576923077 673076923 32 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 253750000000 255312500000 673076923 721153846 33 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 253750000000 255312500000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 255312500000 256875000000 673076923 721153846 32 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 255312500000 256875000000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 256875000000 260000000000 576923077 673076923 32 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 256875000000 258437500000 673076923 721153846 32 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 256875000000 258437500000 721153846 769230770 35 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 258437500000 260000000000 673076923 769230770 35 15) (1/1000) false 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large092
