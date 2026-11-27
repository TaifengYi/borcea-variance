import Borcea.EndpointOuterPadeGrid

namespace Borcea.OuterPade

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private theorem row0 : Covers ⟨5,6,0,(1/2),0,1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),0,(177/250),0⟩ (by decide +kernel)

private theorem row1 : Covers ⟨5,6,(1/2),(3/4),0,1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(707/1000),(867/1000),0⟩ (by decide +kernel)

private theorem row2 : Covers ⟨5,6,(3/4),(7/8),0,(1/4)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(433/500),(117/125),(1773/1000)⟩ (by decide +kernel)

private theorem row3 : Covers ⟨5,6,(3/4),(7/8),(1/4),(1/2)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(433/500),(117/125),0⟩ (by decide +kernel)

private theorem row4 : Covers ⟨5,6,(3/4),(7/8),(1/2),1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(433/500),(117/125),0⟩ (by decide +kernel)

private theorem row5 : Covers ⟨5,6,(7/8),1,0,(1/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),1,(181/125)⟩ (by decide +kernel)

private theorem row6 : Covers ⟨5,6,(7/8),1,(1/8),(3/16)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),1,(793/500)⟩ (by decide +kernel)

private theorem row7 : Covers ⟨5,6,(7/8),1,(3/16),(1/4)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),1,(1773/1000)⟩ (by decide +kernel)

private theorem row8 : Covers ⟨5,6,(7/8),(15/16),(1/4),(3/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),(969/1000),(627/250)⟩ (by decide +kernel)

private theorem row9 : Covers ⟨5,6,(15/16),1,(1/4),(9/32)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(121/125),1,(237/125)⟩ (by decide +kernel)

private theorem row10 : Covers ⟨5,6,(15/16),(31/32),(9/32),(5/16)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(121/125),(197/200),(256/125)⟩ (by decide +kernel)

private theorem row11 : Covers ⟨5,6,(31/32),1,(9/32),(5/16)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(123/125),1,(256/125)⟩ (by decide +kernel)

private theorem row12 : Covers ⟨5,6,(15/16),(31/32),(5/16),(3/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(121/125),(197/200),(627/250)⟩ (by decide +kernel)

private theorem row13 : Covers ⟨5,6,(31/32),1,(5/16),(11/32)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(123/125),1,(2243/1000)⟩ (by decide +kernel)

private theorem row14 : Covers ⟨5,6,(31/32),1,(11/32),(3/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(123/125),1,(627/250)⟩ (by decide +kernel)

private theorem row15 : Covers ⟨5,6,(7/8),(15/16),(3/8),(1/2)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),(969/1000),0⟩ (by decide +kernel)

private theorem row16 : Covers ⟨5,6,(15/16),1,(3/8),(7/16)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(121/125),1,(1773/500)⟩ (by decide +kernel)

private theorem row17 : Covers ⟨5,6,(15/16),1,(7/16),(1/2)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(121/125),1,0⟩ (by decide +kernel)

private theorem row18 : Covers ⟨5,6,(7/8),1,(1/2),(5/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),1,0⟩ (by decide +kernel)

private theorem row19 : Covers ⟨5,6,(7/8),1,(5/8),(3/4)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),1,0⟩ (by decide +kernel)

private theorem row20 : Covers ⟨5,6,(7/8),1,(3/4),1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(187/200),1,0⟩ (by decide +kernel)

private theorem row21 : Covers ⟨5,6,1,(33/32),0,(1/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(181/125)⟩ (by decide +kernel)

private theorem row22 : Covers ⟨5,6,1,(33/32),(1/8),(3/16)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(793/500)⟩ (by decide +kernel)

private theorem row23 : Covers ⟨5,6,1,(33/32),(3/16),(1/4)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(1773/1000)⟩ (by decide +kernel)

private theorem row24 : Covers ⟨5,6,(33/32),(17/16),0,(1/4)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(203/200),(1031/1000),(1773/1000)⟩ (by decide +kernel)

private theorem row25 : Covers ⟨5,6,1,(33/32),(1/4),(9/32)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(237/125)⟩ (by decide +kernel)

private theorem row26 : Covers ⟨5,6,1,(33/32),(9/32),(19/64)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(1967/1000)⟩ (by decide +kernel)

private theorem row27 : Covers ⟨5,6,1,(33/32),(19/64),(5/16)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(256/125)⟩ (by decide +kernel)

private theorem row28 : Covers ⟨5,6,1,(33/32),(5/16),(41/128)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(523/250)⟩ (by decide +kernel)

private theorem row29 : Covers ⟨5,6,1,(33/32),(41/128),(21/64)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(2139/1000)⟩ (by decide +kernel)

private theorem row30 : Covers ⟨5,6,1,(33/32),(21/64),(11/32)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(2243/1000)⟩ (by decide +kernel)

private theorem row31 : Covers ⟨5,6,1,(33/32),(11/32),(3/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(127/125),(627/250)⟩ (by decide +kernel)

private theorem row32 : Covers ⟨5,6,(33/32),(17/16),(1/4),(3/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(203/200),(1031/1000),(627/250)⟩ (by decide +kernel)

private theorem row33 : Covers ⟨5,6,1,(17/16),(3/8),(13/32)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(1031/1000),(579/200)⟩ (by decide +kernel)

private theorem row34 : Covers ⟨5,6,1,(17/16),(13/32),(7/16)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(1031/1000),(1773/500)⟩ (by decide +kernel)

private theorem row35 : Covers ⟨5,6,1,(17/16),(7/16),(1/2)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row36 : Covers ⟨5,6,1,(17/16),(1/2),(5/8)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row37 : Covers ⟨5,6,1,(17/16),(5/8),(3/4)⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row38 : Covers ⟨5,6,1,(17/16),(3/4),1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),1,(1031/1000),0⟩ (by decide +kernel)

private theorem row39 : Covers ⟨5,6,(17/16),(9/8),0,1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(103/100),(1061/1000),0⟩ (by decide +kernel)

private theorem row40 : Covers ⟨5,6,(9/8),(5/4),0,1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(53/50),(1119/1000),0⟩ (by decide +kernel)

private theorem row41 : Covers ⟨5,6,(5/4),(3/2),0,1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(559/500),(49/40),0⟩ (by decide +kernel)

private theorem row42 : Covers ⟨5,6,(3/2),2,0,1⟩ :=
  oneBox _ ⟨(1417/10000),(259/10000),(153/125),(283/200),0⟩ (by decide +kernel)

theorem covered6 : Covers ⟨5,6,0,2,0,1⟩ :=
  (splitK 1 (splitK (1/2) row0 (splitK (3/4) row1 (splitK (7/8) (splitJ (1/2) (splitJ (1/4) row2 row3) row4) (splitJ (1/2) (splitJ (1/4) (splitJ (1/8) row5 (splitJ (3/16) row6 row7)) (splitJ (3/8) (splitK (15/16) row8 (splitJ (5/16) (splitJ (9/32) row9 (splitK (31/32) row10 row11)) (splitK (31/32) row12 (splitJ (11/32) row13 row14)))) (splitK (15/16) row15 (splitJ (7/16) row16 row17)))) (splitJ (3/4) (splitJ (5/8) row18 row19) row20))))) (splitK (3/2) (splitK (5/4) (splitK (9/8) (splitK (17/16) (splitJ (1/2) (splitJ (1/4) (splitK (33/32) (splitJ (1/8) row21 (splitJ (3/16) row22 row23)) row24) (splitJ (3/8) (splitK (33/32) (splitJ (5/16) (splitJ (9/32) row25 (splitJ (19/64) row26 row27)) (splitJ (11/32) (splitJ (21/64) (splitJ (41/128) row28 row29) row30) row31)) row32) (splitJ (7/16) (splitJ (13/32) row33 row34) row35))) (splitJ (3/4) (splitJ (5/8) row36 row37) row38)) row39) row40) row41) row42))

end Borcea.OuterPade
