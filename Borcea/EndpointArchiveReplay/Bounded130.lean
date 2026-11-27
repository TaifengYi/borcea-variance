import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded130

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 352000000000 353562500000 1268653846 1304326923 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 352000000000 352781250000 1304326923 1322163461 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 352000000000 352390625000 1322163461 1340000000 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 352390625000 352781250000 1322163461 1340000000 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 352781250000 353562500000 1304326923 1322163461 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 352781250000 353171875000 1322163461 1340000000 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 353171875000 353562500000 1322163461 1340000000 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded130
