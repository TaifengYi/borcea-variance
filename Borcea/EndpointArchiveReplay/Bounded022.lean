import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded022

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291014892578 291029785156 1071075971 1071371319 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291014892578 291022338867 1071371319 1071518993 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 291014892578 291022338867 1071518993 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 291022338867 291029785156 1071371319 1071518993 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 291022338867 291029785156 1071518993 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded022
