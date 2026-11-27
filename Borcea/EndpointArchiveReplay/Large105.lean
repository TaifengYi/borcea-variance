import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large105

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 460000000000 485000000000 0 384615385 19 15) (1/1000) false 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 485000000000 510000000000 0 384615385 19 15) (1/1000) false 0 56 :=
  (join (mid:=28) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=42) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 460000000000 472500000000 384615385 769230770 35 15) (1/1000) false 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 472500000000 485000000000 384615385 769230770 35 15) (1/1000) false 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 485000000000 497500000000 384615385 769230770 35 15) (1/1000) false 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 497500000000 510000000000 384615385 769230770 34 15) (1/1000) false 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large105
