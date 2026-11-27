import Borcea.EndpointOuterPadeGrid

namespace Borcea.OuterPade

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private theorem row0 : Covers ⟨4,5,0,(1/2),0,1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),0,(177/250),0⟩ (by decide +kernel)

private theorem row1 : Covers ⟨4,5,(1/2),(3/4),0,1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(707/1000),(867/1000),0⟩ (by decide +kernel)

private theorem row2 : Covers ⟨4,5,(3/4),(7/8),0,(1/4)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(433/500),(117/125),(1773/1000)⟩ (by decide +kernel)

private theorem row3 : Covers ⟨4,5,(3/4),(7/8),(1/4),(1/2)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(433/500),(117/125),0⟩ (by decide +kernel)

private theorem row4 : Covers ⟨4,5,(3/4),(7/8),(1/2),1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(433/500),(117/125),0⟩ (by decide +kernel)

private theorem row5 : Covers ⟨4,5,(7/8),1,0,(1/4)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(187/200),1,(1773/1000)⟩ (by decide +kernel)

private theorem row6 : Covers ⟨4,5,(7/8),1,(1/4),(5/16)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(187/200),1,(256/125)⟩ (by decide +kernel)

private theorem row7 : Covers ⟨4,5,(7/8),(15/16),(5/16),(3/8)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(187/200),(969/1000),(627/250)⟩ (by decide +kernel)

private theorem row8 : Covers ⟨4,5,(15/16),1,(5/16),(3/8)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(121/125),1,(627/250)⟩ (by decide +kernel)

private theorem row9 : Covers ⟨4,5,(7/8),(15/16),(3/8),(1/2)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(187/200),(969/1000),0⟩ (by decide +kernel)

private theorem row10 : Covers ⟨4,5,(15/16),1,(3/8),(1/2)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(121/125),1,0⟩ (by decide +kernel)

private theorem row11 : Covers ⟨4,5,(7/8),1,(1/2),(5/8)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(187/200),1,0⟩ (by decide +kernel)

private theorem row12 : Covers ⟨4,5,(7/8),1,(5/8),(3/4)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(187/200),1,0⟩ (by decide +kernel)

private theorem row13 : Covers ⟨4,5,(7/8),1,(3/4),1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(187/200),1,0⟩ (by decide +kernel)

private theorem row14 : Covers ⟨4,5,1,(17/16),0,(1/4)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),(1773/1000)⟩ (by decide +kernel)

private theorem row15 : Covers ⟨4,5,1,(17/16),(1/4),(5/16)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),(256/125)⟩ (by decide +kernel)

private theorem row16 : Covers ⟨4,5,1,(17/16),(5/16),(11/32)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),(2243/1000)⟩ (by decide +kernel)

private theorem row17 : Covers ⟨4,5,1,(17/16),(11/32),(3/8)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),(627/250)⟩ (by decide +kernel)

private theorem row18 : Covers ⟨4,5,1,(17/16),(3/8),(7/16)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),(1773/500)⟩ (by decide +kernel)

private theorem row19 : Covers ⟨4,5,1,(17/16),(7/16),(1/2)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row20 : Covers ⟨4,5,1,(17/16),(1/2),(5/8)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row21 : Covers ⟨4,5,1,(17/16),(5/8),(3/4)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row22 : Covers ⟨4,5,1,(17/16),(3/4),1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row23 : Covers ⟨4,5,(17/16),(35/32),0,(1/2)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(103/100),(523/500),0⟩ (by decide +kernel)

private theorem row24 : Covers ⟨4,5,(17/16),(35/32),(1/2),(3/4)⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(103/100),(523/500),0⟩ (by decide +kernel)

private theorem row25 : Covers ⟨4,5,(17/16),(35/32),(3/4),1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(103/100),(523/500),0⟩ (by decide +kernel)

private theorem row26 : Covers ⟨4,5,(35/32),(9/8),0,1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(209/200),(1061/1000),0⟩ (by decide +kernel)

private theorem row27 : Covers ⟨4,5,(9/8),(5/4),0,1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(53/50),(1119/1000),0⟩ (by decide +kernel)

private theorem row28 : Covers ⟨4,5,(5/4),(3/2),0,1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(559/500),(49/40),0⟩ (by decide +kernel)

private theorem row29 : Covers ⟨4,5,(3/2),2,0,1⟩ :=
  oneBox _ ⟨(647/5000),(29/1000),(153/125),(283/200),0⟩ (by decide +kernel)

theorem covered5 : Covers ⟨4,5,0,2,0,1⟩ :=
  (splitK 1 (splitK (1/2) row0 (splitK (3/4) row1 (splitK (7/8) (splitJ (1/2) (splitJ (1/4) row2 row3) row4) (splitJ (1/2) (splitJ (1/4) row5 (splitJ (3/8) (splitJ (5/16) row6 (splitK (15/16) row7 row8)) (splitK (15/16) row9 row10))) (splitJ (3/4) (splitJ (5/8) row11 row12) row13))))) (splitK (3/2) (splitK (5/4) (splitK (9/8) (splitK (17/16) (splitJ (1/2) (splitJ (1/4) row14 (splitJ (3/8) (splitJ (5/16) row15 (splitJ (11/32) row16 row17)) (splitJ (7/16) row18 row19))) (splitJ (3/4) (splitJ (5/8) row20 row21) row22)) (splitK (35/32) (splitJ (1/2) row23 (splitJ (3/4) row24 row25)) row26)) row27) row28) row29))

end Borcea.OuterPade
