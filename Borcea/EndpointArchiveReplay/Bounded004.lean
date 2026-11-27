import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded004

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 260500000000 262406250000 869615384 919807692 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 260500000000 261453125000 919807692 944903846 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 260500000000 261453125000 944903846 970000000 36 12) (1/1000) true 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 261453125000 262406250000 919807692 944903846 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 261453125000 262406250000 944903846 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded004
