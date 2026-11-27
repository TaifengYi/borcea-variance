import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded099

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 336750000000 338656250000 958573718 1053245192 37 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 338656250000 340562500000 958573718 1053245192 37 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded099
