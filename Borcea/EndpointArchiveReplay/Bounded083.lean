import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded083

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 321500000000 322453125000 1078341346 1100420673 38 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 321500000000 321976562500 1100420673 1111460336 38 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 321500000000 321738281250 1111460336 1122500000 38 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 321738281250 321976562500 1111460336 1122500000 38 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 321976562500 322453125000 1100420673 1111460336 38 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 321976562500 322453125000 1111460336 1122500000 38 12) (1/1000) true 0 34 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=25) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded083
