import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded119

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 348187500000 350093750000 971282051 1072307692 37 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 350093750000 352000000000 971282051 1072307692 37 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded119
