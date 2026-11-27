import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded208

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 504937500000 513515625000 1217948718 1330128205 34 9) (17/2500) true 0 52 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 504937500000 513515625000 1330128205 1442307692 37 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 513515625000 522093750000 1217948718 1330128205 33 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 513515625000 522093750000 1330128205 1442307692 37 9) (17/2500) true 0 52 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded208
