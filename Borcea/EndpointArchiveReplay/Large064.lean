import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large064

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 226406250000 227187500000 714843750 738671875 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 226406250000 226796875000 738671875 750585937 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 226406250000 226601562500 750585937 756542968 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 226406250000 226601562500 756542968 762500000 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 226601562500 226796875000 750585937 756542968 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 226601562500 226796875000 756542968 762500000 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 226796875000 227187500000 738671875 750585937 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 226796875000 226992187500 750585937 756542968 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 226796875000 226992187500 756542968 762500000 35 15) (1/1000) false 0 25 :=
  (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l9 : Range (window 226992187500 227187500000 750585937 756542968 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l10 : Range (window 226992187500 227187500000 756542968 762500000 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large064
