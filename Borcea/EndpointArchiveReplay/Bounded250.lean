import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded250

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 1225500000000 1259812500000 1217948718 1442307692 35 9) (17/2500) true 0 119 :=
  (join (mid:=59) (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=44) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=89) (join (mid:=74) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=104) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l1 : Range (window 1225500000000 1242656250000 1442307692 1666666667 36 9) (17/2500) true 0 116 :=
  (join (mid:=58) (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=43) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=87) (join (mid:=72) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=101) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l2 : Range (window 1242656250000 1259812500000 1442307692 1666666667 36 9) (17/2500) true 0 117 :=
  (join (mid:=58) (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=43) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=87) (join (mid:=72) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=102) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l3 : Range (window 1259812500000 1294125000000 1217948718 1442307692 35 9) (17/2500) true 0 122 :=
  (join (mid:=61) (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=91) (join (mid:=76) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=106) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l4 : Range (window 1259812500000 1276968750000 1442307692 1666666667 36 9) (17/2500) true 0 119 :=
  (join (mid:=59) (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=44) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=89) (join (mid:=74) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=104) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l5 : Range (window 1276968750000 1294125000000 1442307692 1666666667 35 9) (17/2500) true 0 121 :=
  (join (mid:=60) (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=90) (join (mid:=75) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=105) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

end Borcea.ExteriorReplay.Bounded250
