import Borcea.FiveScalar.Energy000
import Borcea.FiveScalar.Energy001
import Borcea.FiveScalar.Energy002

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

def energyLookup (k : ℕ) : EnergyRow :=
  (if k<33 then (if k<16 then (if k<8 then (if k<4 then (if k<2 then (if k<1 then energy0 else energy1) else (if k<3 then energy2 else energy3)) else (if k<6 then (if k<5 then energy4 else energy5) else (if k<7 then energy6 else energy7))) else (if k<12 then (if k<10 then (if k<9 then energy8 else energy9) else (if k<11 then energy10 else energy11)) else (if k<14 then (if k<13 then energy12 else energy13) else (if k<15 then energy14 else energy15)))) else (if k<24 then (if k<20 then (if k<18 then (if k<17 then energy16 else energy17) else (if k<19 then energy18 else energy19)) else (if k<22 then (if k<21 then energy20 else energy21) else (if k<23 then energy22 else energy23))) else (if k<28 then (if k<26 then (if k<25 then energy24 else energy25) else (if k<27 then energy26 else energy27)) else (if k<30 then (if k<29 then energy28 else energy29) else (if k<31 then energy30 else (if k<32 then energy31 else energy32)))))) else (if k<49 then (if k<41 then (if k<37 then (if k<35 then (if k<34 then energy33 else energy34) else (if k<36 then energy35 else energy36)) else (if k<39 then (if k<38 then energy37 else energy38) else (if k<40 then energy39 else energy40))) else (if k<45 then (if k<43 then (if k<42 then energy41 else energy42) else (if k<44 then energy43 else energy44)) else (if k<47 then (if k<46 then energy45 else energy46) else (if k<48 then energy47 else energy48)))) else (if k<57 then (if k<53 then (if k<51 then (if k<50 then energy49 else energy50) else (if k<52 then energy51 else energy52)) else (if k<55 then (if k<54 then energy53 else energy54) else (if k<56 then energy55 else energy56))) else (if k<61 then (if k<59 then (if k<58 then energy57 else energy58) else (if k<60 then energy59 else energy60)) else (if k<63 then (if k<62 then energy61 else energy62) else (if k<64 then energy63 else (if k<65 then energy64 else energy65)))))))

end Borcea.LowDegreeCover.FiveScalar
