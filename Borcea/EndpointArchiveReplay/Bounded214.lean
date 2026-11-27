import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded214

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 522093750000 530671875000 1217948718 1330128205 33 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 522093750000 530671875000 1330128205 1442307692 36 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 530671875000 539250000000 1217948718 1330128205 33 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 530671875000 539250000000 1330128205 1442307692 36 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded214
