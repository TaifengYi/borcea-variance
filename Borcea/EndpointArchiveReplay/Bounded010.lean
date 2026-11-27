import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 279562500000 283375000000 769230769 869615384 34 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 279562500000 281468750000 869615384 919807692 34 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 279562500000 281468750000 919807692 970000000 36 12) (1/1000) true 0 30 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 281468750000 283375000000 869615384 919807692 34 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 281468750000 283375000000 919807692 970000000 36 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded010
