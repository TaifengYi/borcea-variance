import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large086

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 236562500000 238125000000 673076923 721153846 34 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 236562500000 237343750000 721153846 745192308 34 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 236562500000 236953125000 745192308 769230770 35 15) (1/1000) false 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 236953125000 237343750000 745192308 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 237343750000 238125000000 721153846 745192308 34 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 237343750000 238125000000 745192308 769230770 35 15) (1/1000) false 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Large086
