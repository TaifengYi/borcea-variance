import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded025

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291059570312 291089355468 1070485276 1071075971 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291059570312 291074462890 1071075971 1071371319 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 291059570312 291067016601 1071371319 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 291067016601 291074462890 1071371319 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 291074462890 291089355468 1071075971 1071371319 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 291074462890 291081909179 1071371319 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 291081909179 291089355468 1071371319 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded025
