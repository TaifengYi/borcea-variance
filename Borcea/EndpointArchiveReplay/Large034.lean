import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large034

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 211562500000 213125000000 630729167 675781250 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 211562500000 212343750000 675781250 698307292 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 211562500000 211953125000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 211953125000 212343750000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 212343750000 213125000000 675781250 698307292 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 212343750000 212734375000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 212734375000 213125000000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large034
