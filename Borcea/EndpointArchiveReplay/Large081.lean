import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large081

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 233437500000 235000000000 673076923 721153846 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 233437500000 234218750000 721153846 745192308 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 233437500000 233828125000 745192308 757211539 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 233437500000 233828125000 757211539 769230770 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 233828125000 234218750000 745192308 757211539 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 233828125000 234218750000 757211539 769230770 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 234218750000 235000000000 721153846 745192308 34 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l7 : Range (window 234218750000 234609375000 745192308 769230770 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l8 : Range (window 234609375000 235000000000 745192308 769230770 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large081
