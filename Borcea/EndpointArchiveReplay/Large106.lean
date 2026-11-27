import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Large106

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 510000000000 560000000000 0 384615385 20 15) (1/1000) false 0 60 :=
  (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 510000000000 522500000000 384615385 769230770 34 15) (1/1000) false 0 55 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 522500000000 535000000000 384615385 769230770 33 15) (1/1000) false 0 57 :=
  (join (mid:=28) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=42) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 535000000000 547500000000 384615385 769230770 33 15) (1/1000) false 0 58 :=
  (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=43) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 547500000000 560000000000 384615385 769230770 33 15) (1/1000) false 0 59 :=
  (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=44) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 560000000000 610000000000 0 384615385 20 15) (1/1000) false 0 65 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (join (mid:=56) (fromList (by decide +kernel)) (fromList (by decide +kernel)))))

theorem l6 : Range (window 560000000000 572500000000 384615385 769230770 32 15) (1/1000) false 0 60 :=
  (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l7 : Range (window 572500000000 585000000000 384615385 769230770 32 15) (1/1000) false 0 62 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=46) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l8 : Range (window 585000000000 597500000000 384615385 769230770 32 15) (1/1000) false 0 63 :=
  (join (mid:=31) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=47) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l9 : Range (window 597500000000 610000000000 384615385 769230770 31 15) (1/1000) false 0 64 :=
  (join (mid:=32) (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=48) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Large106
