import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 260000000000 272500000000 0 384615385 25 15) (1/1000) false 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 272500000000 285000000000 0 384615385 25 15) (1/1000) false 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 285000000000 297500000000 0 384615385 24 15) (1/1000) false 0 33 :=
  (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 297500000000 310000000000 0 384615385 23 15) (1/1000) false 0 35 :=
  (join (mid:=17) (join (mid:=8) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=26) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large093
