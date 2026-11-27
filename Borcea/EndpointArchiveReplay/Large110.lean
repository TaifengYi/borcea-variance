import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large110

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 1060000000000 1172500000000 0 384615385 17 12) (1/1000) false 0 122 :=
  (join (mid:=61) (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=91) (join (mid:=76) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=106) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l1 : Range (window 1172500000000 1285000000000 0 384615385 15 12) (1/1000) false 0 134 :=
  (join (mid:=67) (join (mid:=33) (join (mid:=16) (fromList (by decide +kernel)) (join (mid:=24) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=50) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=58) (fromList (by decide +kernel)) (fromList (by decide +kernel))))) (join (mid:=100) (join (mid:=83) (fromList (by decide +kernel)) (join (mid:=91) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=117) (join (mid:=108) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=125) (fromList (by decide +kernel)) (fromList (by decide +kernel))))))

theorem l2 : Range (window 1285000000000 1397500000000 0 384615385 15 12) (1/1000) false 0 145 :=
  (join (mid:=72) (join (mid:=36) (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=54) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=63) (fromList (by decide +kernel)) (fromList (by decide +kernel))))) (join (mid:=108) (join (mid:=90) (join (mid:=81) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=99) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=126) (join (mid:=117) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=135) (fromList (by decide +kernel)) (fromList (by decide +kernel))))))

theorem l3 : Range (window 1397500000000 1510000000000 0 384615385 14 12) (1/1000) false 0 156 :=
  (join (mid:=78) (join (mid:=39) (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=58) (join (mid:=48) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=68) (fromList (by decide +kernel)) (fromList (by decide +kernel))))) (join (mid:=117) (join (mid:=97) (join (mid:=87) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=107) (fromList (by decide +kernel)) (fromList (by decide +kernel)))) (join (mid:=136) (join (mid:=126) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=146) (fromList (by decide +kernel)) (fromList (by decide +kernel))))))

end Borcea.ExteriorReplay.Large110
