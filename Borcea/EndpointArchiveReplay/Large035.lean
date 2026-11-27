import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large035

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 213125000000 216250000000 540625000 630729167 32 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 213125000000 214687500000 630729167 675781250 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 213125000000 213906250000 675781250 698307292 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 213125000000 213515625000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 213515625000 213906250000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 213906250000 214687500000 675781250 698307292 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 213906250000 214687500000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 214687500000 216250000000 630729167 675781250 33 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 214687500000 215468750000 675781250 698307292 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 214687500000 215468750000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l10 : Range (window 215468750000 216250000000 675781250 698307292 33 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l11 : Range (window 215468750000 216250000000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large035
