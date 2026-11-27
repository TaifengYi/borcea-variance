import Borcea.EndpointExteriorFineGrid

namespace Borcea.ExteriorFineGrid

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem row0 : (List.range 24).all (good 0) = true := by decide +kernel
private theorem row1 : (List.range 24).all (good 1) = true := by decide +kernel
private theorem row2 : (List.range 24).all (good 2) = true := by decide +kernel
private theorem row3 : (List.range 24).all (good 3) = true := by decide +kernel
private theorem row4 : (List.range 24).all (good 4) = true := by decide +kernel
private theorem row5 : (List.range 24).all (good 5) = true := by decide +kernel
private theorem row6 : (List.range 24).all (good 6) = true := by decide +kernel
private theorem row7 : (List.range 24).all (good 7) = true := by decide +kernel
private theorem row8 : (List.range 24).all (good 8) = true := by decide +kernel
private theorem row9 : (List.range 24).all (good 9) = true := by decide +kernel
private theorem row10 : (List.range 24).all (good 10) = true := by decide +kernel
private theorem row11 : (List.range 24).all (good 11) = true := by decide +kernel
private theorem row12 : (List.range 24).all (good 12) = true := by decide +kernel
private theorem row13 : (List.range 24).all (good 13) = true := by decide +kernel
private theorem row14 : (List.range 24).all (good 14) = true := by decide +kernel
private theorem row15 : (List.range 24).all (good 15) = true := by decide +kernel
private theorem row16 : (List.range 24).all (good 16) = true := by decide +kernel
private theorem row17 : (List.range 24).all (good 17) = true := by decide +kernel
private theorem row18 : (List.range 24).all (good 18) = true := by decide +kernel
private theorem row19 : (List.range 24).all (good 19) = true := by decide +kernel
private theorem row20 : (List.range 24).all (good 20) = true := by decide +kernel
private theorem row21 : (List.range 24).all (good 21) = true := by decide +kernel
private theorem row22 : (List.range 24).all (good 22) = true := by decide +kernel
private theorem row23 : (List.range 24).all (good 23) = true := by decide +kernel
private theorem row24 : (List.range 24).all (good 24) = true := by decide +kernel
private theorem row25 : (List.range 24).all (good 25) = true := by decide +kernel
private theorem row26 : (List.range 24).all (good 26) = true := by decide +kernel
private theorem row27 : (List.range 24).all (good 27) = true := by decide +kernel
private theorem row28 : (List.range 24).all (good 28) = true := by decide +kernel
private theorem row29 : (List.range 24).all (good 29) = true := by decide +kernel
private theorem row30 : (List.range 24).all (good 30) = true := by decide +kernel
private theorem row31 : (List.range 24).all (good 31) = true := by decide +kernel
private theorem row32 : (List.range 24).all (good 32) = true := by decide +kernel

theorem good_of_range (i b : ℕ) (hi : i<33) (hb : b<24) : good i b = true := by
  have H : (List.range 24).all (good i) = true := by
    interval_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
  exact List.all_eq_true.mp H b (List.mem_range.mpr hb)

end Borcea.ExteriorFineGrid