import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded147

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 383250000000 389500000000 1054615384 1197307692 39 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 383250000000 386375000000 1197307692 1268653846 38 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 383250000000 384812500000 1268653846 1340000000 40 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 384812500000 386375000000 1268653846 1340000000 39 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 386375000000 389500000000 1197307692 1268653846 38 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 386375000000 387937500000 1268653846 1340000000 39 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 387937500000 389500000000 1268653846 1340000000 39 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded147
