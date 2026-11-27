import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 402000000000 410578125000 769230769 940516826 35 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 402000000000 410578125000 940516826 1111802884 35 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 410578125000 419156250000 769230769 940516826 36 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 410578125000 419156250000 940516826 1111802884 37 9) (17/2500) true 0 42 :=
  (join (mid:=21) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=31) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded150
