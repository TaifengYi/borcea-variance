import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded162

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 436312500000 438457031250 1468810096 1518780048 40 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 436312500000 437384765625 1518780048 1543765024 40 9) (17/2500) true 0 43 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=32) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 436312500000 437384765625 1543765024 1568750000 41 9) (17/2500) true 0 43 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=32) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 437384765625 438457031250 1518780048 1543765024 40 9) (17/2500) true 0 43 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=32) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 437384765625 438457031250 1543765024 1568750000 41 9) (17/2500) true 0 43 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=32) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded162
