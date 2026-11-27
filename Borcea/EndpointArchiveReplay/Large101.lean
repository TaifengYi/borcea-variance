import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large101

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 335000000000 347500000000 384615385 576923077 30 15) (1/1000) false 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 335000000000 341250000000 576923077 769230770 36 15) (1/1000) false 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 341250000000 347500000000 576923077 769230770 36 15) (1/1000) false 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 347500000000 360000000000 384615385 576923077 29 15) (1/1000) false 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 347500000000 353750000000 576923077 769230770 35 15) (1/1000) false 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 353750000000 360000000000 576923077 769230770 35 15) (1/1000) false 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large101
