import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded140

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 364500000000 367625000000 1197307692 1268653846 39 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 364500000000 366062500000 1268653846 1304326923 38 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 364500000000 365281250000 1304326923 1340000000 39 10) (1/400) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 365281250000 366062500000 1304326923 1340000000 39 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 366062500000 367625000000 1268653846 1304326923 38 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 366062500000 366843750000 1304326923 1340000000 39 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 366843750000 367625000000 1304326923 1340000000 39 10) (1/400) true 0 38 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=28) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded140
