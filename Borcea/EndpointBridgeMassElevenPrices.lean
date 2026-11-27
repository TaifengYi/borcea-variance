import Borcea.EndpointBridgeFifthPrices

namespace Borcea.CompactFock.Fifth

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mass119_det : priceFrom (14/100) (1/25) (1/5) (300*(3/2)) (119/10)<1 := by decide +kernel

theorem mass119_1_0 : smallImagPrice (14/100) (18/100) 334 (1079/100) (119/10) (228/1000) 81 (1/10)<1 := by decide +kernel

theorem mass119_1_1 : largeImagPrice (14/100) (18/100) 334 610 (119/10) (1/250) (228/1000) (3/10) 115 (1/75)<1 := by decide +kernel

theorem mass119_1_2 : largeImagPrice (14/100) (18/100) 334 610 (119/10) (1/250) (3/10) (45/100) 107 (1/100)<1 := by decide +kernel

theorem mass119_1_3 : largeImagPrice (14/100) (18/100) 334 610 (119/10) (1/250) (45/100) (1) 85 (1/200)<1 := by decide +kernel

theorem mass119_2_0 : smallImagPrice (18/100) (1/5) 300 (1079/100) (119/10) (251/1000) 77 (1/10)<1 := by decide +kernel

theorem mass119_2_1 : largeImagPrice (18/100) (1/5) 300 369 (119/10) (1/250) (251/1000) (3/10) 110 (1/75)<1 := by decide +kernel

theorem mass119_2_2 : largeImagPrice (18/100) (1/5) 300 369 (119/10) (1/250) (3/10) (45/100) 104 (1/90)<1 := by decide +kernel

theorem mass119_2_3 : largeImagPrice (18/100) (1/5) 300 369 (119/10) (1/250) (45/100) (1) 81 (1/150)<1 := by decide +kernel

end Borcea.CompactFock.Fifth
