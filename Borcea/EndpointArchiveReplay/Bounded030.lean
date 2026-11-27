import Borcea.EndpointArchiveLight

namespace Borcea.ExteriorReplay.Bounded030

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l0 : Range (window 291178710937 291238281250 1069303886 1070485276 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l1 : Range (window 291178710937 291208496093 1070485276 1071075971 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l2 : Range (window 291178710937 291193603515 1071075971 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l3 : Range (window 291193603515 291208496093 1071075971 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l4 : Range (window 291208496093 291238281250 1070485276 1071075971 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l5 : Range (window 291208496093 291223388671 1071075971 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

theorem l6 : Range (window 291223388671 291238281250 1071075971 1071666667 37 12) (1/1000) true 0 31 :=
  (join (mid:=15) (fromList (by decide +kernel)) (fromList (by decide +kernel)))

end Borcea.ExteriorReplay.Bounded030
