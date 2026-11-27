import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large062

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 225625000000 226015625000 738671875 750585937 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 225625000000 225820312500 750585937 756542968 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 225625000000 225722656250 756542968 759521484 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 225625000000 225722656250 759521484 762500000 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 225722656250 225820312500 756542968 759521484 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 225722656250 225820312500 759521484 762500000 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 225820312500 226015625000 750585937 756542968 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 225820312500 225917968750 756542968 762500000 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 225917968750 226015625000 756542968 762500000 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large062
