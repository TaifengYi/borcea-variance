import Borcea.EndpointOuterShapeCover

namespace Borcea.EndpointShape

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem row0 : Covers 299 (7/250) ⟨(9/4),(25/8),0,(1/2)⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

private theorem row1 : Covers 299 (7/250) ⟨(9/4),(25/8),(1/2),(5/8)⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

private theorem row2 : Covers 299 (7/250) ⟨(9/4),(25/8),(5/8),(11/16)⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

private theorem row3 : Covers 299 (7/250) ⟨(9/4),(25/8),(11/16),(3/4)⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

private theorem row4 : Covers 299 (7/250) ⟨(9/4),(43/16),(3/4),(13/16)⟩ :=
  oneBox _ (19/200) (39/1000) (by decide +kernel)

private theorem row5 : Covers 299 (7/250) ⟨(43/16),(25/8),(3/4),(25/32)⟩ :=
  oneBox _ (103/1000) (9/250) (by decide +kernel)

private theorem row6 : Covers 299 (7/250) ⟨(43/16),(25/8),(25/32),(13/16)⟩ :=
  oneBox _ (103/1000) (9/250) (by decide +kernel)

private theorem row7 : Covers 299 (7/250) ⟨(9/4),(43/16),(13/16),(7/8)⟩ :=
  oneBox _ (19/200) (39/1000) (by decide +kernel)

private theorem row8 : Covers 299 (7/250) ⟨(43/16),(93/32),(13/16),(27/32)⟩ :=
  oneBox _ (99/1000) (9/250) (by decide +kernel)

private theorem row9 : Covers 299 (7/250) ⟨(93/32),(25/8),(13/16),(27/32)⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row10 : Covers 299 (7/250) ⟨(43/16),(93/32),(27/32),(7/8)⟩ :=
  oneBox _ (99/1000) (9/250) (by decide +kernel)

private theorem row11 : Covers 299 (7/250) ⟨(93/32),(25/8),(27/32),(7/8)⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row12 : Covers 299 (7/250) ⟨(9/4),(43/16),(7/8),(15/16)⟩ :=
  oneBox _ (19/200) (39/1000) (by decide +kernel)

private theorem row13 : Covers 299 (7/250) ⟨(43/16),(93/32),(7/8),(29/32)⟩ :=
  oneBox _ (99/1000) (9/250) (by decide +kernel)

private theorem row14 : Covers 299 (7/250) ⟨(93/32),(25/8),(7/8),(29/32)⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row15 : Covers 299 (7/250) ⟨(43/16),(93/32),(29/32),(15/16)⟩ :=
  oneBox _ (99/1000) (9/250) (by decide +kernel)

private theorem row16 : Covers 299 (7/250) ⟨(93/32),(25/8),(29/32),(15/16)⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row17 : Covers 299 (7/250) ⟨(9/4),(43/16),(15/16),1⟩ :=
  oneBox _ (19/200) (39/1000) (by decide +kernel)

private theorem row18 : Covers 299 (7/250) ⟨(43/16),(93/32),(15/16),1⟩ :=
  oneBox _ (99/1000) (9/250) (by decide +kernel)

private theorem row19 : Covers 299 (7/250) ⟨(93/32),(25/8),(15/16),(31/32)⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row20 : Covers 299 (7/250) ⟨(93/32),(25/8),(31/32),1⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row21 : Covers 299 (7/250) ⟨(9/4),(43/16),1,(17/16)⟩ :=
  oneBox _ (19/200) (39/1000) (by decide +kernel)

private theorem row22 : Covers 299 (7/250) ⟨(43/16),(93/32),1,(33/32)⟩ :=
  oneBox _ (99/1000) (9/250) (by decide +kernel)

private theorem row23 : Covers 299 (7/250) ⟨(93/32),(25/8),1,(65/64)⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row24 : Covers 299 (7/250) ⟨(93/32),(25/8),(65/64),(33/32)⟩ :=
  oneBox _ (103/1000) (17/500) (by decide +kernel)

private theorem row25 : Covers 299 (7/250) ⟨(43/16),(25/8),(33/32),(17/16)⟩ :=
  oneBox _ (103/1000) (9/250) (by decide +kernel)

private theorem row26 : Covers 299 (7/250) ⟨(9/4),(25/8),(17/16),(9/8)⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

private theorem row27 : Covers 299 (7/250) ⟨(9/4),(25/8),(9/8),(5/4)⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

private theorem row28 : Covers 299 (7/250) ⟨(9/4),(25/8),(5/4),(3/2)⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

private theorem row29 : Covers 299 (7/250) ⟨(9/4),(25/8),(3/2),2⟩ :=
  oneBox _ (103/1000) (39/1000) (by decide +kernel)

theorem outerCover299 : Covers 299 (7/250) ⟨9/4,(25/8),0,2⟩ :=
  (splitK 1 (splitK (1/2) row0 (splitK (3/4) (splitK (5/8) row1 (splitK (11/16) row2 row3)) (splitK (7/8) (splitK (13/16) (splitA (43/16) row4 (splitK (25/32) row5 row6)) (splitA (43/16) row7 (splitK (27/32) (splitA (93/32) row8 row9) (splitA (93/32) row10 row11)))) (splitK (15/16) (splitA (43/16) row12 (splitK (29/32) (splitA (93/32) row13 row14) (splitA (93/32) row15 row16))) (splitA (43/16) row17 (splitA (93/32) row18 (splitK (31/32) row19 row20))))))) (splitK (3/2) (splitK (5/4) (splitK (9/8) (splitK (17/16) (splitA (43/16) row21 (splitK (33/32) (splitA (93/32) row22 (splitK (65/64) row23 row24)) row25)) row26) row27) row28) row29))

end Borcea.EndpointShape
