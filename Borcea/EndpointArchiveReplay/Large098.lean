import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large098

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 297500000000 303750000000 384615385 576923077 28 15) (1/1000) false 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 297500000000 300625000000 576923077 769230770 36 15) (1/1000) false 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 300625000000 303750000000 576923077 769230770 35 15) (1/1000) false 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 303750000000 310000000000 384615385 576923077 27 15) (1/1000) false 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 303750000000 306875000000 576923077 769230770 35 15) (1/1000) false 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 306875000000 310000000000 576923077 769230770 35 15) (1/1000) false 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large098
