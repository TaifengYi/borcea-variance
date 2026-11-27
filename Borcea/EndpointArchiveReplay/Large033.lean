import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large033

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 210000000000 211562500000 630729167 675781250 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 210000000000 210781250000 675781250 698307292 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 210000000000 210390625000 698307292 709570313 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 210000000000 210390625000 709570313 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 210390625000 210781250000 698307292 709570313 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 210390625000 210781250000 709570313 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 210781250000 211562500000 675781250 698307292 33 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 210781250000 211171875000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 211171875000 211562500000 698307292 720833334 34 15) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large033
