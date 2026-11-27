import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded060

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 294812500000 295289062500 1052764423 1062215545 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 294812500000 295050781250 1062215545 1066941106 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 294812500000 295050781250 1066941106 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 295050781250 295289062500 1062215545 1066941106 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 295050781250 295289062500 1066941106 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 295289062500 295765625000 1052764423 1062215545 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 295289062500 295527343750 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 295527343750 295765625000 1062215545 1071666667 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded060
