import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded110

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 344375000000 345328125000 1122820513 1148076923 39 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded110
