import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large100

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 310000000000 316250000000 384615385 576923077 27 15) (1/1000) false 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 310000000000 313125000000 576923077 769230770 35 15) (1/1000) false 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 313125000000 316250000000 576923077 769230770 35 15) (1/1000) false 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 316250000000 322500000000 384615385 576923077 27 15) (1/1000) false 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 316250000000 319375000000 576923077 769230770 35 15) (1/1000) false 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 319375000000 322500000000 576923077 769230770 35 15) (1/1000) false 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 322500000000 335000000000 384615385 576923077 30 15) (1/1000) false 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l7 : Range (window 322500000000 328750000000 576923077 673076923 30 15) (1/1000) false 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l8 : Range (window 322500000000 328750000000 673076923 769230770 35 15) (1/1000) false 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l9 : Range (window 328750000000 331875000000 576923077 769230770 34 15) (1/1000) false 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l10 : Range (window 331875000000 335000000000 576923077 769230770 34 15) (1/1000) false 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large100
