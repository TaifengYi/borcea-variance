import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large103

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 360000000000 372500000000 384615385 576923077 28 15) (1/1000) false 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 360000000000 366250000000 576923077 769230770 35 15) (1/1000) false 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 366250000000 372500000000 576923077 769230770 34 15) (1/1000) false 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 372500000000 385000000000 384615385 576923077 32 15) (1/1000) false 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 372500000000 378750000000 576923077 769230770 34 15) (1/1000) false 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 378750000000 385000000000 576923077 769230770 34 15) (1/1000) false 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 385000000000 397500000000 384615385 576923077 35 15) (1/1000) false 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l7 : Range (window 385000000000 391250000000 576923077 769230770 34 15) (1/1000) false 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l8 : Range (window 391250000000 397500000000 576923077 769230770 36 15) (1/1000) false 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l9 : Range (window 397500000000 410000000000 384615385 576923077 37 15) (1/1000) false 0 43 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=32) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l10 : Range (window 397500000000 410000000000 576923077 769230770 31 15) (1/1000) false 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large103
