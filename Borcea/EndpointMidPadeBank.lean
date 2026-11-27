import Borcea.EndpointMidPadeGrid

namespace Borcea.MidPade
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem row0 : Covers ⟨(3/2),(9/4),(3/8),(63/80),0,(23/100)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row1 : Covers ⟨(3/2),(9/4),(63/80),(159/160),0,(23/100)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row2 : Covers ⟨(3/2),(9/4),(159/160),(351/320),0,(23/100)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row3 : Covers ⟨(3/2),(9/4),(351/320),(6/5),0,(23/100)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row4 : Covers ⟨(3/2),(9/4),(3/8),(93/160),(23/100),1⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row5 : Covers ⟨(3/2),(9/4),(93/160),(219/320),(23/100),1⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row6 : Covers ⟨(3/2),(9/4),(219/320),(471/640),(23/100),(261/800)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row7 : Covers ⟨(3/2),(15/8),(471/640),(63/80),(23/100),(89/320)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row8 : Covers ⟨(15/8),(9/4),(471/640),(63/80),(23/100),(89/320)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row9 : Covers ⟨(3/2),(9/4),(471/640),(63/80),(89/320),(261/800)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row10 : Covers ⟨(3/2),(9/4),(219/320),(63/80),(261/800),(169/400)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row11 : Covers ⟨(3/2),(9/4),(219/320),(63/80),(169/400),(123/200)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row12 : Covers ⟨(3/2),(9/4),(219/320),(63/80),(123/200),(323/400)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row13 : Covers ⟨(3/2),(9/4),(219/320),(63/80),(323/400),1⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row14 : Covers ⟨(3/2),(15/8),(63/80),(537/640),(23/100),(89/320)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row15 : Covers ⟨(3/2),(15/8),(537/640),(57/64),(23/100),(89/320)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row16 : Covers ⟨(15/8),(9/4),(63/80),(537/640),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row17 : Covers ⟨(15/8),(9/4),(63/80),(537/640),(813/3200),(89/320)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row18 : Covers ⟨(15/8),(9/4),(537/640),(57/64),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row19 : Covers ⟨(15/8),(9/4),(537/640),(57/64),(813/3200),(89/320)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row20 : Covers ⟨(3/2),(15/8),(63/80),(57/64),(89/320),(261/800)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row21 : Covers ⟨(15/8),(9/4),(63/80),(57/64),(89/320),(261/800)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row22 : Covers ⟨(3/2),(15/8),(57/64),(603/640),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row23 : Covers ⟨(3/2),(15/8),(603/640),(159/160),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row24 : Covers ⟨(3/2),(15/8),(57/64),(159/160),(813/3200),(89/320)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row25 : Covers ⟨(15/8),(9/4),(57/64),(603/640),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row26 : Covers ⟨(15/8),(9/4),(57/64),(603/640),(813/3200),(89/320)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row27 : Covers ⟨(15/8),(9/4),(603/640),(159/160),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row28 : Covers ⟨(15/8),(9/4),(603/640),(159/160),(813/3200),(89/320)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row29 : Covers ⟨(3/2),(15/8),(57/64),(159/160),(89/320),(261/800)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row30 : Covers ⟨(15/8),(9/4),(57/64),(159/160),(89/320),(261/800)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row31 : Covers ⟨(3/2),(15/8),(63/80),(57/64),(261/800),(169/400)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row32 : Covers ⟨(15/8),(9/4),(63/80),(57/64),(261/800),(169/400)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row33 : Covers ⟨(3/2),(15/8),(57/64),(159/160),(261/800),(169/400)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row34 : Covers ⟨(15/8),(9/4),(57/64),(159/160),(261/800),(169/400)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row35 : Covers ⟨(3/2),(9/4),(63/80),(57/64),(169/400),(83/160)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row36 : Covers ⟨(3/2),(9/4),(57/64),(159/160),(169/400),(83/160)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row37 : Covers ⟨(3/2),(9/4),(63/80),(159/160),(83/160),(123/200)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row38 : Covers ⟨(3/2),(9/4),(63/80),(159/160),(123/200),(569/800)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row39 : Covers ⟨(3/2),(9/4),(63/80),(159/160),(569/800),(323/400)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row40 : Covers ⟨(3/2),(9/4),(63/80),(159/160),(323/400),1⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row41 : Covers ⟨(3/2),(15/8),(159/160),(351/320),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row42 : Covers ⟨(3/2),(15/8),(159/160),(351/320),(813/3200),(89/320)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row43 : Covers ⟨(15/8),(9/4),(159/160),(669/640),(23/100),(813/3200)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row44 : Covers ⟨(15/8),(9/4),(159/160),(669/640),(813/3200),(89/320)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row45 : Covers ⟨(15/8),(9/4),(669/640),(351/320),(23/100),(89/320)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row46 : Covers ⟨(3/2),(15/8),(159/160),(351/320),(89/320),(261/800)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row47 : Covers ⟨(15/8),(9/4),(159/160),(351/320),(89/320),(261/800)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row48 : Covers ⟨(3/2),(15/8),(159/160),(351/320),(261/800),(169/400)⟩ :=
  oneBox _ ⟨(99/1250),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row49 : Covers ⟨(15/8),(9/4),(159/160),(351/320),(261/800),(169/400)⟩ :=
  oneBox _ ⟨(217/2500),(423/10000),0,0,0⟩ (by decide +kernel)

private theorem row50 : Covers ⟨(3/2),(9/4),(159/160),(351/320),(169/400),(83/160)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row51 : Covers ⟨(3/2),(9/4),(159/160),(351/320),(83/160),(123/200)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row52 : Covers ⟨(3/2),(9/4),(351/320),(6/5),(23/100),(123/200)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row53 : Covers ⟨(3/2),(9/4),(159/160),(6/5),(123/200),(323/400)⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

private theorem row54 : Covers ⟨(3/2),(9/4),(159/160),(6/5),(323/400),1⟩ :=
  oneBox _ ⟨(217/2500),(473/10000),0,0,0⟩ (by decide +kernel)

theorem moderate_cover : Covers ⟨3/2,9/4,3/8,6/5,0,1⟩ :=
  (splitJ (23/100) (splitK (63/80) row0 (splitK (159/160) row1 (splitK (351/320) row2 row3))) (splitK (63/80) (splitK (93/160) row4 (splitK (219/320) row5 (splitJ (123/200) (splitJ (169/400) (splitJ (261/800) (splitK (471/640) row6 (splitJ (89/320) (splitA (15/8) row7 row8) row9)) row10) row11) (splitJ (323/400) row12 row13)))) (splitK (159/160) (splitJ (123/200) (splitJ (169/400) (splitJ (261/800) (splitK (57/64) (splitJ (89/320) (splitA (15/8) (splitK (537/640) row14 row15) (splitK (537/640) (splitJ (813/3200) row16 row17) (splitJ (813/3200) row18 row19))) (splitA (15/8) row20 row21)) (splitJ (89/320) (splitA (15/8) (splitJ (813/3200) (splitK (603/640) row22 row23) row24) (splitK (603/640) (splitJ (813/3200) row25 row26) (splitJ (813/3200) row27 row28))) (splitA (15/8) row29 row30))) (splitK (57/64) (splitA (15/8) row31 row32) (splitA (15/8) row33 row34))) (splitJ (83/160) (splitK (57/64) row35 row36) row37)) (splitJ (323/400) (splitJ (569/800) row38 row39) row40)) (splitJ (123/200) (splitK (351/320) (splitJ (169/400) (splitJ (261/800) (splitJ (89/320) (splitA (15/8) (splitJ (813/3200) row41 row42) (splitK (669/640) (splitJ (813/3200) row43 row44) row45)) (splitA (15/8) row46 row47)) (splitA (15/8) row48 row49)) (splitJ (83/160) row50 row51)) row52) (splitJ (323/400) row53 row54)))))

end Borcea.MidPade

