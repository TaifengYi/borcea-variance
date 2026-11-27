import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded055

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 293859375000 294335937500 1052764423 1062215545 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 293859375000 294097656250 1062215545 1066941106 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 293859375000 294097656250 1066941106 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 294097656250 294335937500 1062215545 1066941106 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 294097656250 294335937500 1066941106 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded055
