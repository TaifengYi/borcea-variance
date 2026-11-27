import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded171

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 457757812500 462046875000 1368870192 1468810096 37 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 457757812500 459902343750 1468810096 1518780048 37 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 457757812500 459902343750 1518780048 1568750000 39 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 459902343750 462046875000 1468810096 1518780048 37 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 459902343750 462046875000 1518780048 1568750000 38 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded171
