import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded160

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 436312500000 440601562500 1168990384 1368870192 37 9) (17/2500) true 0 45 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 440601562500 444890625000 1168990384 1368870192 37 9) (17/2500) true 0 45 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 444890625000 449179687500 1168990384 1368870192 37 9) (17/2500) true 0 45 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 449179687500 453468750000 1168990384 1368870192 36 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded160
