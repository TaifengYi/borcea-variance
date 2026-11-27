import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded245

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 1088250000000 1122562500000 1217948718 1442307692 40 9) (17/2500) true 0 105 :=
  (join (mid:=52) (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=78) (join (mid:=65) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=91) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l1 : Range (window 1122562500000 1156875000000 1217948718 1442307692 37 9) (17/2500) true 0 109 :=
  (join (mid:=54) (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=81) (join (mid:=67) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=95) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l2 : Range (window 1156875000000 1191187500000 1217948718 1442307692 36 9) (17/2500) true 0 112 :=
  (join (mid:=56) (join (mid:=28) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=42) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=84) (join (mid:=70) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=98) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l3 : Range (window 1191187500000 1225500000000 1217948718 1442307692 36 9) (17/2500) true 0 115 :=
  (join (mid:=57) (join (mid:=28) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=42) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=86) (join (mid:=71) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=100) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

end Borcea.ExteriorReplay.Bounded245
