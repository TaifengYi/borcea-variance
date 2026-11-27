import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded042

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291833984375 291953125000 1066941106 1069303886 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291833984375 291893554687 1069303886 1070485276 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 291833984375 291893554687 1070485276 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 291893554687 291953125000 1069303886 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded042
