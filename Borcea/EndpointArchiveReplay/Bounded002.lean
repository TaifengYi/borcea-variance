import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded002

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 245250000000 247156250000 769230769 868333334 35 12) (1/1000) true 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 247156250000 249062500000 769230769 868333334 35 12) (1/1000) true 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 249062500000 250968750000 769230769 868333334 34 12) (1/1000) true 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 250968750000 252875000000 769230769 868333334 34 12) (1/1000) true 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 252875000000 256687500000 769230769 868333334 35 12) (1/1000) true 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 256687500000 260500000000 769230769 868333334 35 12) (1/1000) true 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded002
