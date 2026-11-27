import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded165

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 440601562500 442746093750 1468810096 1518780048 40 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 440601562500 441673828125 1518780048 1543765024 41 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 440601562500 441673828125 1543765024 1568750000 40 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 441673828125 442746093750 1518780048 1543765024 41 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 441673828125 442746093750 1543765024 1568750000 40 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded165
