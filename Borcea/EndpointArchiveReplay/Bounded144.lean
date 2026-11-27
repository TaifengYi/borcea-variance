import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded144

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 373875000000 377000000000 1197307692 1268653846 38 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 373875000000 375437500000 1268653846 1304326923 38 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 373875000000 375437500000 1304326923 1340000000 39 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 375437500000 377000000000 1268653846 1304326923 38 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 375437500000 377000000000 1304326923 1340000000 39 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded144
