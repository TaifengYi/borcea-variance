import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded011

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 283375000000 287187500000 769230769 869615384 34 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 283375000000 285281250000 869615384 970000000 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 285281250000 287187500000 869615384 970000000 36 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 287187500000 291000000000 769230769 869615384 34 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 287187500000 289093750000 869615384 970000000 36 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 289093750000 291000000000 869615384 970000000 36 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded011
