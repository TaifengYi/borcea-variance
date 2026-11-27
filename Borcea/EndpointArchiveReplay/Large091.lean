import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 247500000000 253750000000 384615385 576923077 31 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 247500000000 250625000000 576923077 673076923 32 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 247500000000 249062500000 673076923 721153846 33 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 247500000000 248281250000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 248281250000 249062500000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 249062500000 250625000000 673076923 721153846 33 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 249062500000 250625000000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 250625000000 253750000000 576923077 673076923 32 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 250625000000 252187500000 673076923 721153846 33 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 250625000000 252187500000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l10 : Range (window 252187500000 253750000000 673076923 721153846 33 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l11 : Range (window 252187500000 253750000000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large091
