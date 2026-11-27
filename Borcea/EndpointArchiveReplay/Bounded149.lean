import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded149

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 395750000000 402000000000 1054615384 1197307692 38 10) (1/400) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 395750000000 398875000000 1197307692 1268653846 38 10) (1/400) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 395750000000 398875000000 1268653846 1340000000 40 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 398875000000 402000000000 1197307692 1268653846 37 10) (1/400) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 398875000000 402000000000 1268653846 1340000000 40 10) (1/400) true 0 41 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded149
