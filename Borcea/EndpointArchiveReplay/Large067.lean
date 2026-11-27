import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large067

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 227968750000 228750000000 714843750 738671875 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 227968750000 228359375000 738671875 750585937 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 227968750000 228164062500 750585937 762500000 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 228164062500 228359375000 750585937 762500000 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 228359375000 228750000000 738671875 750585937 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 228359375000 228554687500 750585937 762500000 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 228554687500 228750000000 750585937 762500000 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large067
