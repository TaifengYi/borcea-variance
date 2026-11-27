import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded126

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 352000000000 358250000000 769230769 911923076 30 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 352000000000 358250000000 911923076 1054615384 35 10) (1/400) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 358250000000 364500000000 769230769 911923076 29 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 358250000000 364500000000 911923076 1054615384 35 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 364500000000 370750000000 769230769 1054615384 37 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 370750000000 377000000000 769230769 1054615384 37 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded126
