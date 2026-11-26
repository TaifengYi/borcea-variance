import Borcea.SixScalar.Energy000
import Borcea.SixScalar.Energy001
import Borcea.SixScalar.Energy002

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

def energyLookup (k : ℕ) : DegreeEnergyRow 6 :=
  (if k<34 then (if k<17 then (if k<8 then (if k<4 then (if k<2 then (if k<1 then energy0 else energy1) else (if k<3 then energy2 else energy3)) else (if k<6 then (if k<5 then energy4 else energy5) else (if k<7 then energy6 else energy7))) else (if k<12 then (if k<10 then (if k<9 then energy8 else energy9) else (if k<11 then energy10 else energy11)) else (if k<14 then (if k<13 then energy12 else energy13) else (if k<15 then energy14 else (if k<16 then energy15 else energy16))))) else (if k<25 then (if k<21 then (if k<19 then (if k<18 then energy17 else energy18) else (if k<20 then energy19 else energy20)) else (if k<23 then (if k<22 then energy21 else energy22) else (if k<24 then energy23 else energy24))) else (if k<29 then (if k<27 then (if k<26 then energy25 else energy26) else (if k<28 then energy27 else energy28)) else (if k<31 then (if k<30 then energy29 else energy30) else (if k<32 then energy31 else (if k<33 then energy32 else energy33)))))) else (if k<51 then (if k<42 then (if k<38 then (if k<36 then (if k<35 then energy34 else energy35) else (if k<37 then energy36 else energy37)) else (if k<40 then (if k<39 then energy38 else energy39) else (if k<41 then energy40 else energy41))) else (if k<46 then (if k<44 then (if k<43 then energy42 else energy43) else (if k<45 then energy44 else energy45)) else (if k<48 then (if k<47 then energy46 else energy47) else (if k<49 then energy48 else (if k<50 then energy49 else energy50))))) else (if k<59 then (if k<55 then (if k<53 then (if k<52 then energy51 else energy52) else (if k<54 then energy53 else energy54)) else (if k<57 then (if k<56 then energy55 else energy56) else (if k<58 then energy57 else energy58))) else (if k<63 then (if k<61 then (if k<60 then energy59 else energy60) else (if k<62 then energy61 else energy62)) else (if k<65 then (if k<64 then energy63 else energy64) else (if k<66 then energy65 else (if k<67 then energy66 else energy67)))))))

end Borcea.LowDegreeCover.SixScalar
