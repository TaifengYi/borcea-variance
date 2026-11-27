import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded164

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 440601562500 444890625000 1368870192 1418840144 41 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 440601562500 444890625000 1418840144 1468810096 40 9) (17/2500) true 0 44 :=
  (join (mid:=22) (join (mid:=11) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=33) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded164
