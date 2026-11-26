import Borcea.SixScalar.EnergyLookup
import Borcea.SixScalar.LogLookup
import Borcea.SixScalar.PowerLookup

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

def tables : DegreeTables 6 := ⟨energyLookup,logLookup,powerLookup,(30782193287/17179869184),by decide +kernel⟩

end Borcea.LowDegreeCover.SixScalar
