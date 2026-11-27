import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded120

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 348187500000 350093750000 1072307692 1122820513 38 12) (1/1000) true 0 37 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded120
