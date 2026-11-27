import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded174

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 470625000000 487781250000 769230769 993589743 30 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 470625000000 479203125000 993589743 1217948718 33 9) (17/2500) true 0 49 :=
  (join (mid:=24) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=36) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l2 : Range (window 479203125000 487781250000 993589743 1217948718 33 9) (17/2500) true 0 50 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=37) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l3 : Range (window 487781250000 504937500000 769230769 993589743 29 9) (17/2500) true 0 52 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l4 : Range (window 487781250000 496359375000 993589743 1217948718 33 9) (17/2500) true 0 51 :=
  (join (mid:=25) (join (mid:=12) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=38) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l5 : Range (window 496359375000 504937500000 993589743 1217948718 32 9) (17/2500) true 0 52 :=
  (join (mid:=26) (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=39) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded174
