import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded220

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 573562500000 582140625000 1217948718 1442307692 37 9) (17/2500) true 0 58 :=
  (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=43) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 582140625000 590718750000 1217948718 1442307692 37 9) (17/2500) true 0 58 :=
  (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=43) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 590718750000 599296875000 1217948718 1442307692 37 9) (17/2500) true 0 59 :=
  (join (mid:=29) (join (mid:=14) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=44) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 599296875000 607875000000 1217948718 1442307692 36 9) (17/2500) true 0 60 :=
  (join (mid:=30) (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=45) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded220
