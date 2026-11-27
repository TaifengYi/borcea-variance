import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded172

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 462046875000 466335937500 1368870192 1468810096 37 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 466335937500 470625000000 1368870192 1468810096 37 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded172
