import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded100

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 336750000000 338656250000 1053245192 1100580929 38 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded100
