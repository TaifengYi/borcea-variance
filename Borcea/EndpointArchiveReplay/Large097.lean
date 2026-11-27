import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large097

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 285000000000 291250000000 384615385 576923077 28 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 285000000000 288125000000 576923077 673076923 30 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 285000000000 288125000000 673076923 769230770 35 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 288125000000 291250000000 576923077 673076923 30 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 288125000000 291250000000 673076923 769230770 34 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 291250000000 297500000000 384615385 576923077 28 15) (1/1000) false 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 291250000000 294375000000 576923077 673076923 30 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 291250000000 294375000000 673076923 769230770 34 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 294375000000 297500000000 576923077 673076923 29 15) (1/1000) false 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l9 : Range (window 294375000000 297500000000 673076923 769230770 34 15) (1/1000) false 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large097
