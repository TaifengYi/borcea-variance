import Borcea.QuarticScalarData.Log000
import Borcea.QuarticScalarData.Log001
import Borcea.QuarticScalarData.Log002
import Borcea.QuarticScalarData.Log003

namespace Borcea.LowDegreeCover.QuarticScalar

open FiniteCells
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def logs (k : ℕ) : LogRow := (if k<50 then (if k<25 then (if k<12 then (if k<6 then (if k<3 then (if k<1 then row0 else (if k<2 then row1 else row2)) else (if k<4 then row3 else (if k<5 then row4 else row5))) else (if k<9 then (if k<7 then row6 else (if k<8 then row7 else row8)) else (if k<10 then row9 else (if k<11 then row10 else row11)))) else (if k<18 then (if k<15 then (if k<13 then row12 else (if k<14 then row13 else row14)) else (if k<16 then row15 else (if k<17 then row16 else row17))) else (if k<21 then (if k<19 then row18 else (if k<20 then row19 else row20)) else (if k<23 then (if k<22 then row21 else row22) else (if k<24 then row23 else row24))))) else (if k<37 then (if k<31 then (if k<28 then (if k<26 then row25 else (if k<27 then row26 else row27)) else (if k<29 then row28 else (if k<30 then row29 else row30))) else (if k<34 then (if k<32 then row31 else (if k<33 then row32 else row33)) else (if k<35 then row34 else (if k<36 then row35 else row36)))) else (if k<43 then (if k<40 then (if k<38 then row37 else (if k<39 then row38 else row39)) else (if k<41 then row40 else (if k<42 then row41 else row42))) else (if k<46 then (if k<44 then row43 else (if k<45 then row44 else row45)) else (if k<48 then (if k<47 then row46 else row47) else (if k<49 then row48 else row49)))))) else (if k<75 then (if k<62 then (if k<56 then (if k<53 then (if k<51 then row50 else (if k<52 then row51 else row52)) else (if k<54 then row53 else (if k<55 then row54 else row55))) else (if k<59 then (if k<57 then row56 else (if k<58 then row57 else row58)) else (if k<60 then row59 else (if k<61 then row60 else row61)))) else (if k<68 then (if k<65 then (if k<63 then row62 else (if k<64 then row63 else row64)) else (if k<66 then row65 else (if k<67 then row66 else row67))) else (if k<71 then (if k<69 then row68 else (if k<70 then row69 else row70)) else (if k<73 then (if k<72 then row71 else row72) else (if k<74 then row73 else row74))))) else (if k<87 then (if k<81 then (if k<78 then (if k<76 then row75 else (if k<77 then row76 else row77)) else (if k<79 then row78 else (if k<80 then row79 else row80))) else (if k<84 then (if k<82 then row81 else (if k<83 then row82 else row83)) else (if k<85 then row84 else (if k<86 then row85 else row86)))) else (if k<93 then (if k<90 then (if k<88 then row87 else (if k<89 then row88 else row89)) else (if k<91 then row90 else (if k<92 then row91 else row92))) else (if k<96 then (if k<94 then row93 else (if k<95 then row94 else row95)) else (if k<98 then (if k<97 then row96 else row97) else (if k<99 then row98 else row99)))))))

end Borcea.LowDegreeCover.QuarticScalar
