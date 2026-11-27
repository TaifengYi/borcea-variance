import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large104

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 410000000000 435000000000 0 384615385 20 15) (1/1000) false 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 435000000000 460000000000 0 384615385 21 15) (1/1000) false 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 410000000000 422500000000 384615385 576923077 24 15) (1/1000) false 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 410000000000 422500000000 576923077 769230770 33 15) (1/1000) false 0 45 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 422500000000 435000000000 384615385 576923077 23 15) (1/1000) false 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 422500000000 435000000000 576923077 769230770 32 15) (1/1000) false 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 435000000000 447500000000 384615385 576923077 23 15) (1/1000) false 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l7 : Range (window 435000000000 447500000000 576923077 769230770 32 15) (1/1000) false 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l8 : Range (window 447500000000 460000000000 384615385 576923077 22 15) (1/1000) false 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l9 : Range (window 447500000000 460000000000 576923077 769230770 31 15) (1/1000) false 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large104
