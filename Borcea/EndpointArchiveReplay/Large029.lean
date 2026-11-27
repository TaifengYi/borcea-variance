import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large029

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 200000000000 210000000000 0 350000000 21 13) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 200000000000 205000000000 350000000 525000000 26 13) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 200000000000 202500000000 525000000 612500000 28 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 200000000000 202500000000 612500000 700000001 32 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 202500000000 205000000000 525000000 612500000 28 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 202500000000 205000000000 612500000 700000001 32 13) (1/1000) false 0 23 :=
  (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 205000000000 210000000000 350000000 525000000 26 13) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 205000000000 207500000000 525000000 700000001 33 13) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 207500000000 210000000000 525000000 700000001 33 13) (1/1000) false 0 24 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large029
