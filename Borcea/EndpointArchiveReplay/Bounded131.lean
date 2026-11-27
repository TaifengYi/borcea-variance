import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded131

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 353562500000 355125000000 1268653846 1304326923 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 353562500000 354343750000 1304326923 1322163461 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 353562500000 354343750000 1322163461 1340000000 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 354343750000 355125000000 1304326923 1322163461 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 354343750000 355125000000 1322163461 1340000000 39 10) (1/400) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded131
