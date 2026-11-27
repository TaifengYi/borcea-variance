import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 377000000000 380125000000 1054615384 1197307692 37 10) (1/400) true 0 39 :=
  (join (mid:=19) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=29) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 380125000000 383250000000 1054615384 1197307692 37 10) (1/400) true 0 40 :=
  (join (mid:=20) (join (mid:=10) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=30) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded145
