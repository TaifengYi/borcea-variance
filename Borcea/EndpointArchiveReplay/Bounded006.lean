import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded006

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 264312500000 268125000000 769230769 869615384 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 264312500000 266218750000 869615384 919807692 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 264312500000 265265625000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 265265625000 266218750000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 266218750000 268125000000 869615384 919807692 35 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 266218750000 267171875000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 267171875000 268125000000 919807692 970000000 36 12) (1/1000) true 0 29 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded006
