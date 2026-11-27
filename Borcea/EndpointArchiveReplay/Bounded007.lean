import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded007

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 268125000000 271937500000 769230769 869615384 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 268125000000 270031250000 869615384 919807692 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 268125000000 269078125000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 269078125000 270031250000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 270031250000 271937500000 869615384 919807692 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 270031250000 270984375000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 270984375000 271937500000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded007
