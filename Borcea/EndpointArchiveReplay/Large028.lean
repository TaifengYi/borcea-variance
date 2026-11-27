import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 190000000000 200000000000 0 333333333 20 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 190000000000 195000000000 333333333 500000000 25 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 190000000000 192500000000 500000000 583333333 27 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 190000000000 192500000000 583333333 666666667 31 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 192500000000 195000000000 500000000 666666667 32 13) (1/1000) false 0 22 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 195000000000 200000000000 333333333 500000000 25 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 195000000000 197500000000 500000000 666666667 32 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 197500000000 200000000000 500000000 666666667 32 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large028
