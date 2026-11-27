import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded001

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 237625000000 239531250000 769230769 868333334 35 12) (1/1000) true 0 26 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 239531250000 241437500000 769230769 868333334 35 12) (1/1000) true 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 241437500000 243343750000 769230769 868333334 35 12) (1/1000) true 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 243343750000 245250000000 769230769 868333334 35 12) (1/1000) true 0 27 :=
  (join (mid:=13) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded001
