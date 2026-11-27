import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded230

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 642187500000 650765625000 1442307692 1554487179 37 9) (17/2500) true 0 63 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=47) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 642187500000 650765625000 1554487179 1666666667 40 9) (17/2500) true 0 62 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=46) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 650765625000 659343750000 1442307692 1554487179 36 9) (17/2500) true 0 64 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 650765625000 659343750000 1554487179 1666666667 39 9) (17/2500) true 0 63 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=47) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 659343750000 667921875000 1442307692 1554487179 36 9) (17/2500) true 0 65 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (join (mid:=56) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l5 : Range (window 659343750000 667921875000 1554487179 1666666667 39 9) (17/2500) true 0 64 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l6 : Range (window 667921875000 676500000000 1442307692 1554487179 36 9) (17/2500) true 0 66 :=
  (join (mid:=33) (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=49) (fromList (by decide +kernel)) (join (mid:=57) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l7 : Range (window 667921875000 676500000000 1554487179 1666666667 39 9) (17/2500) true 0 65 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (join (mid:=56) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

end Borcea.ExteriorReplay.Bounded230
