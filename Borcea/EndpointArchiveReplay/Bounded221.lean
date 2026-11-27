import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded221

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 607875000000 616453125000 1217948718 1442307692 36 9) (17/2500) true 0 61 :=
  (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 616453125000 625031250000 1217948718 1442307692 36 9) (17/2500) true 0 62 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=46) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 625031250000 633609375000 1217948718 1442307692 36 9) (17/2500) true 0 62 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=46) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 633609375000 642187500000 1217948718 1442307692 36 9) (17/2500) true 0 63 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=47) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 642187500000 650765625000 1217948718 1442307692 36 9) (17/2500) true 0 64 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 650765625000 659343750000 1217948718 1442307692 35 9) (17/2500) true 0 65 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (join (mid:=56) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l6 : Range (window 659343750000 667921875000 1217948718 1442307692 35 9) (17/2500) true 0 66 :=
  (join (mid:=33) (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=49) (fromList (by decide +kernel)) (join (mid:=57) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l7 : Range (window 667921875000 676500000000 1217948718 1442307692 35 9) (17/2500) true 0 67 :=
  (join (mid:=33) (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=50) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=58) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

end Borcea.ExteriorReplay.Bounded221
