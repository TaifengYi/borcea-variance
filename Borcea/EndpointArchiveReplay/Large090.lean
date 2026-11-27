import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large090

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 244375000000 247500000000 576923077 673076923 32 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 244375000000 245937500000 673076923 721153846 33 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 244375000000 245156250000 721153846 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 245156250000 245937500000 721153846 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 245937500000 247500000000 673076923 721153846 33 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 245937500000 246718750000 721153846 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 246718750000 247500000000 721153846 769230770 35 15) (1/1000) false 0 28 :=
  (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large090
