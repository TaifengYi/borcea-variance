import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 504937500000 522093750000 769230769 993589743 29 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 504937500000 513515625000 993589743 1217948718 32 9) (17/2500) true 0 52 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 513515625000 522093750000 993589743 1217948718 32 9) (17/2500) true 0 53 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 522093750000 539250000000 769230769 993589743 28 9) (17/2500) true 0 55 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=41) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 522093750000 539250000000 993589743 1217948718 36 9) (17/2500) true 0 54 :=
  (join (mid:=27) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=40) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded175
