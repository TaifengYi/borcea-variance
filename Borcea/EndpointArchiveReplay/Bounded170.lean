import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 453468750000 457757812500 1368870192 1468810096 37 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 453468750000 455613281250 1468810096 1518780048 37 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 453468750000 454541015625 1518780048 1568750000 41 9) (17/2500) true 0 45 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 454541015625 455613281250 1518780048 1568750000 41 9) (17/2500) true 0 45 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 455613281250 457757812500 1468810096 1518780048 37 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 455613281250 457757812500 1518780048 1568750000 39 9) (17/2500) true 0 46 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=34) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded170
