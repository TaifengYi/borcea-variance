import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded096

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 332937500000 334843750000 1034182692 1078341346 37 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 332937500000 333890625000 1078341346 1100420673 37 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 332937500000 333890625000 1100420673 1122500000 38 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 333890625000 334843750000 1078341346 1100420673 37 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 333890625000 334843750000 1100420673 1122500000 38 12) (1/1000) true 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded096
