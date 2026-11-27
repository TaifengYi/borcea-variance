import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large026

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 170000000000 180000000000 0 300000000 19 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 170000000000 175000000000 300000000 450000000 24 13) (1/1000) false 0 20 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 170000000000 172500000000 450000000 600000000 29 13) (1/1000) false 0 20 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 172500000000 175000000000 450000000 600000000 29 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 175000000000 180000000000 300000000 450000000 23 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 175000000000 177500000000 450000000 600000000 29 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 177500000000 180000000000 450000000 600000000 29 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large026
