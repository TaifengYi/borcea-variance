import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded058

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 294812500000 295765625000 996057692 1033862179 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 295765625000 296718750000 996057692 1033862179 37 12) (1/1000) true 0 32 :=
  (join (mid:=16) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded058
