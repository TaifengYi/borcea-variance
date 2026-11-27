import Borcea.EndpointOuterShapeCover

namespace Borcea.EndpointShape

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem row0 : Covers 599 (1/1000) ⟨(9/4),6,0,(1/2)⟩ :=
  oneBox _ (101/1000) (7/250) (by decide +kernel)

private theorem row1 : Covers 599 (1/1000) ⟨(9/4),6,(1/2),(5/8)⟩ :=
  oneBox _ (101/1000) (7/250) (by decide +kernel)

private theorem row2 : Covers 599 (1/1000) ⟨(9/4),(33/8),(5/8),(11/16)⟩ :=
  oneBox _ (83/1000) (7/250) (by decide +kernel)

private theorem row3 : Covers 599 (1/1000) ⟨(9/4),(33/8),(11/16),(3/4)⟩ :=
  oneBox _ (83/1000) (7/250) (by decide +kernel)

private theorem row4 : Covers 599 (1/1000) ⟨(33/8),6,(5/8),(11/16)⟩ :=
  oneBox _ (101/1000) (21/1000) (by decide +kernel)

private theorem row5 : Covers 599 (1/1000) ⟨(33/8),(81/16),(11/16),(3/4)⟩ :=
  oneBox _ (23/250) (21/1000) (by decide +kernel)

private theorem row6 : Covers 599 (1/1000) ⟨(81/16),6,(11/16),(23/32)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row7 : Covers 599 (1/1000) ⟨(81/16),6,(23/32),(3/4)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row8 : Covers 599 (1/1000) ⟨(9/4),(51/16),(3/4),(7/8)⟩ :=
  oneBox _ (73/1000) (7/250) (by decide +kernel)

private theorem row9 : Covers 599 (1/1000) ⟨(51/16),(33/8),(3/4),(7/8)⟩ :=
  oneBox _ (83/1000) (23/1000) (by decide +kernel)

private theorem row10 : Covers 599 (1/1000) ⟨(9/4),(33/8),(7/8),1⟩ :=
  oneBox _ (83/1000) (7/250) (by decide +kernel)

private theorem row11 : Covers 599 (1/1000) ⟨(33/8),(81/16),(3/4),(13/16)⟩ :=
  oneBox _ (23/250) (21/1000) (by decide +kernel)

private theorem row12 : Covers 599 (1/1000) ⟨(81/16),6,(3/4),(25/32)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row13 : Covers 599 (1/1000) ⟨(81/16),6,(25/32),(13/16)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row14 : Covers 599 (1/1000) ⟨(33/8),(81/16),(13/16),(7/8)⟩ :=
  oneBox _ (23/250) (21/1000) (by decide +kernel)

private theorem row15 : Covers 599 (1/1000) ⟨(81/16),6,(13/16),(27/32)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row16 : Covers 599 (1/1000) ⟨(81/16),6,(27/32),(7/8)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row17 : Covers 599 (1/1000) ⟨(33/8),(81/16),(7/8),1⟩ :=
  oneBox _ (23/250) (21/1000) (by decide +kernel)

private theorem row18 : Covers 599 (1/1000) ⟨(81/16),6,(7/8),(29/32)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row19 : Covers 599 (1/1000) ⟨(81/16),6,(29/32),(15/16)⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row20 : Covers 599 (1/1000) ⟨(81/16),6,(15/16),1⟩ :=
  oneBox _ (101/1000) (19/1000) (by decide +kernel)

private theorem row21 : Covers 599 (1/1000) ⟨(9/4),(33/8),1,(9/8)⟩ :=
  oneBox _ (83/1000) (7/250) (by decide +kernel)

private theorem row22 : Covers 599 (1/1000) ⟨(33/8),6,1,(33/32)⟩ :=
  oneBox _ (101/1000) (21/1000) (by decide +kernel)

private theorem row23 : Covers 599 (1/1000) ⟨(33/8),6,(33/32),(17/16)⟩ :=
  oneBox _ (101/1000) (21/1000) (by decide +kernel)

private theorem row24 : Covers 599 (1/1000) ⟨(33/8),6,(17/16),(9/8)⟩ :=
  oneBox _ (101/1000) (21/1000) (by decide +kernel)

private theorem row25 : Covers 599 (1/1000) ⟨(9/4),6,(9/8),(5/4)⟩ :=
  oneBox _ (101/1000) (7/250) (by decide +kernel)

private theorem row26 : Covers 599 (1/1000) ⟨(9/4),6,(5/4),(3/2)⟩ :=
  oneBox _ (101/1000) (7/250) (by decide +kernel)

private theorem row27 : Covers 599 (1/1000) ⟨(9/4),6,(3/2),2⟩ :=
  oneBox _ (101/1000) (7/250) (by decide +kernel)

theorem outerCover599 : Covers 599 (1/1000) ⟨9/4,6,0,2⟩ :=
  (splitK 1 (splitK (1/2) row0 (splitK (3/4) (splitK (5/8) row1 (splitA (33/8) (splitK (11/16) row2 row3) (splitK (11/16) row4 (splitA (81/16) row5 (splitK (23/32) row6 row7))))) (splitA (33/8) (splitK (7/8) (splitA (51/16) row8 row9) row10) (splitK (7/8) (splitK (13/16) (splitA (81/16) row11 (splitK (25/32) row12 row13)) (splitA (81/16) row14 (splitK (27/32) row15 row16))) (splitA (81/16) row17 (splitK (15/16) (splitK (29/32) row18 row19) row20)))))) (splitK (3/2) (splitK (5/4) (splitK (9/8) (splitA (33/8) row21 (splitK (17/16) (splitK (33/32) row22 row23) row24)) row25) row26) row27))

end Borcea.EndpointShape
