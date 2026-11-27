import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large027

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 180000000000 190000000000 0 333333333 21 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 180000000000 185000000000 333333333 500000000 26 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 180000000000 182500000000 500000000 583333333 28 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 180000000000 182500000000 583333333 666666667 31 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 182500000000 185000000000 500000000 583333333 28 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 182500000000 185000000000 583333333 666666667 31 13) (1/1000) false 0 21 :=
  (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 185000000000 190000000000 333333333 500000000 26 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 185000000000 187500000000 500000000 583333333 28 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 185000000000 187500000000 583333333 666666667 31 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 187500000000 190000000000 500000000 583333333 27 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l10 : Range (window 187500000000 190000000000 583333333 666666667 31 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large027
