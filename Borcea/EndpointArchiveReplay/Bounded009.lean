import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded009

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 275750000000 279562500000 769230769 869615384 34 12) (1/1000) true 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 275750000000 277656250000 869615384 919807692 34 12) (1/1000) true 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 275750000000 277656250000 919807692 970000000 36 12) (1/1000) true 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 277656250000 279562500000 869615384 919807692 34 12) (1/1000) true 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 277656250000 279562500000 919807692 970000000 36 12) (1/1000) true 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded009
