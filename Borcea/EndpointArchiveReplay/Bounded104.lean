import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded104

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 340562500000 342468750000 958573718 1053245192 37 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

theorem l1 : Range (window 342468750000 344375000000 958573718 1053245192 37 12) (1/1000) true 0 36 :=
  (join (mid:=18) (join (mid:=9) (fromList (by decide +kernel)) (fromList (by decide +kernel))) (join (mid:=27) (fromList (by decide +kernel)) (fromList (by decide +kernel))))

end Borcea.ExteriorReplay.Bounded104
