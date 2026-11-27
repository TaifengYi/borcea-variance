import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large089

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 241250000000 244375000000 576923077 673076923 33 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 241250000000 242812500000 673076923 721153846 33 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 241250000000 242031250000 721153846 745192308 33 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 241250000000 242031250000 745192308 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 242031250000 242812500000 721153846 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 242812500000 244375000000 673076923 721153846 33 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 242812500000 243593750000 721153846 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 243593750000 244375000000 721153846 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large089
