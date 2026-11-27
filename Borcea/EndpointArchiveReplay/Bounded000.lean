import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded000

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 230000000000 231906250000 769230769 818782051 33 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 230000000000 231906250000 818782051 868333334 35 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 231906250000 233812500000 769230769 818782051 33 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 231906250000 233812500000 818782051 868333334 35 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 233812500000 235718750000 769230769 818782051 33 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 233812500000 235718750000 818782051 868333334 35 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 235718750000 237625000000 769230769 868333334 35 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded000
