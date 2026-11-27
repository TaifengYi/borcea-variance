import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 453468750000 457757812500 1168990384 1368870192 36 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 457757812500 462046875000 1168990384 1368870192 36 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 462046875000 470625000000 1168990384 1268930288 33 9) (17/2500) true 0 48 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 462046875000 470625000000 1268930288 1368870192 36 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded169
