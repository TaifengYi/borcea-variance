import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 470625000000 471161132812 1638621795 1652644231 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 471161132812 471697265625 1638621795 1652644231 39 9) (17/2500) true 0 47 :=
  (join (mid:=23) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=35) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded180
