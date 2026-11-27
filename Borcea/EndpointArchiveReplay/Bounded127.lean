import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded127

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 377000000000 383250000000 769230769 1054615384 36 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 383250000000 389500000000 769230769 1054615384 36 10) (1/400) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 389500000000 395750000000 769230769 1054615384 36 10) (1/400) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 395750000000 402000000000 769230769 1054615384 36 10) (1/400) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded127
